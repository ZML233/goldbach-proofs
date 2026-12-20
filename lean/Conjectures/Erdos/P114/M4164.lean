import Conjectures.Erdos.P114.M4034
import Conjectures.Erdos.P114.M4033
import Conjectures.Erdos.P114.M3233
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I240Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I240 : Rows grid tA010W011 10 11 240 241 :=
  rows_single (checked_row grid tA010W011 10 11 240 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨501520000,589360000⟩,⟨-76611800,-42249200⟩,⟨-75401500,-43246000⟩,⟨73012800,109820000⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I240Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I241Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I241 : Rows grid tA010W011 10 11 241 242 :=
  rows_single (checked_row grid tA010W011 10 11 241 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨589240000,673900000⟩,⟨-71704100,-38203200⟩,⟨-72946700,-41246800⟩,⟨74355400,111227900⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I241Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I242Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I242 : Rows grid tA010W011 10 11 242 243 :=
  rows_single (checked_row grid tA010W011 10 11 242 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨673780000,754780000⟩,⟨-66621600,-34063400⟩,⟨-70448200,-39223800⟩,⟨75651800,112567400⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I242Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I243Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I243 : Rows grid tA010W011 10 11 243 244 :=
  rows_single (checked_row grid tA010W011 10 11 243 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨754660000,831560000⟩,⟨-61379500,-29842400⟩,⟨-67907900,-37175600⟩,⟨76902000,113840400⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I243Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I244Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I244 : Rows grid tA010W011 10 11 244 245 :=
  rows_single (checked_row grid tA010W011 10 11 244 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨831440000,903840000⟩,⟨-55989200,-25550000⟩,⟨-65325800,-35106400⟩,⟨78107400,115045000⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I244Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I245Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨14,29⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I245 : Rows grid tA010W011 10 11 245 246 :=
  rows_single (checked_row grid tA010W011 10 11 245 ⟨1310720000,⟨-949340000,-880160000⟩,⟨903720000,971220000⟩,⟨-50464000,-21194600⟩,⟨-62703800,-33016200⟩,⟨79265200,116179300⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I245Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I246Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨19,20⟩,false,3276800⟩,⟨⟨20,21⟩,false,3276800⟩,⟨⟨21,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩,⟨⟨24,25⟩,false,3276800⟩,⟨⟨25,26⟩,false,3276800⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,30⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I246 : Rows grid tA010W011 10 11 246 247 :=
  rows_single (checked_row grid tA010W011 10 11 246 ⟨1310720000,⟨-880280000,-806320000⟩,⟨971100000,1033360000⟩,⟨-44819100,-16788800⟩,⟨-60045700,-30905000⟩,⟨80375400,117245200⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I246Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I247Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨17,18⟩,false,3276800⟩,⟨⟨18,19⟩,false,3276800⟩,⟨⟨19,20⟩,false,3276800⟩,⟨⟨20,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩,⟨⟨24,27⟩,false,3276800⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,31⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I247 : Rows grid tA010W011 10 11 247 248 :=
  rows_single (checked_row grid tA010W011 10 11 247 ⟨1310720000,⟨-806440000,-728120000⟩,⟨1033240000,1089880000⟩,⟨-39064000,-12342400⟩,⟨-57349600,-28775600⟩,⟨81436600,118238900⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I247Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I248Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,18⟩,false,3276800⟩,⟨⟨18,21⟩,false,3276800⟩,⟨⟨21,24⟩,false,3276800⟩,⟨⟨24,28⟩,false,3276800⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,31⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I248 : Rows grid tA010W011 10 11 248 249 :=
  rows_single (checked_row grid tA010W011 10 11 248 ⟨1310720000,⟨-728240000,-645980000⟩,⟨1089760000,1140500000⟩,⟨-33215800,-7866600⟩,⟨-54621200,-26629400⟩,⟨82448800,119162300⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I248Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I249Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩,⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩,⟨⟨21,24⟩,false,3276800⟩,⟨⟨24,28⟩,false,3276800⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,32⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I249 : Rows grid tA010W011 10 11 249 250 :=
  rows_single (checked_row grid tA010W011 10 11 249 ⟨1310720000,⟨-646100000,-560340000⟩,⟨1140380000,1184920000⟩,⟨-27287800,-3372600⟩,⟨-51858600,-24466400⟩,⟨83412000,120013500⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I249Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I250Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,21⟩,false,3276800⟩,⟨⟨21,25⟩,false,3276800⟩,⟨⟨25,29⟩,false,3276800⟩],[⟨⟨1,2⟩,true,0⟩,⟨⟨2,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,32⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I250 : Rows grid tA010W011 10 11 250 251 :=
  rows_single (checked_row grid tA010W011 10 11 250 ⟨1310720000,⟨-560460000,-471660000⟩,⟨1184800000,1222940000⟩,⟨-21293300,1533300⟩,⟨-49063700,-22288000⟩,⟨84324800,120790600⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I250Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I251Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,20⟩,false,3276800⟩,⟨⟨20,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩],[⟨⟨3,32⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I251 : Rows grid tA010W011 10 11 251 252 :=
  rows_single (checked_row grid tA010W011 10 11 251 ⟨1310720000,⟨-471780000,-380420000⟩,⟨1222820000,1254340000⟩,⟨-15247500,7639900⟩,⟨-46240300,-20098400⟩,⟨85185800,121497400⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I251Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I252Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,false,3276800⟩,⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,20⟩,false,3276800⟩,⟨⟨20,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩],[⟨⟨3,32⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I252 : Rows grid tA010W011 10 11 252 253 :=
  rows_single (checked_row grid tA010W011 10 11 252 ⟨1310720000,⟨-380540000,-287120000⟩,⟨1254220000,1278920000⟩,⟨-9165600,13729400⟩,⟨-43388400,-17894800⟩,⟨85996400,122130100⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I252Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I253Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,false,3276800⟩,⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,20⟩,false,3276800⟩,⟨⟨20,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩],[⟨⟨5,32⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I253 : Rows grid tA010W011 10 11 253 254 :=
  rows_single (checked_row grid tA010W011 10 11 253 ⟨1310720000,⟨-287240000,-192260000⟩,⟨1278800000,1296580000⟩,⟨-3060900,19784700⟩,⟨-40511800,-15681400⟩,⟨86755200,122690600⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I253Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I254Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,20⟩,false,3276800⟩,⟨⟨20,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩],[⟨⟨6,32⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I254 : Rows grid tA010W011 10 11 254 255 :=
  rows_single (checked_row grid tA010W011 10 11 254 ⟨1310720000,⟨-192380000,-96360000⟩,⟨1296460000,1307220000⟩,⟨2247000,25794400⟩,⟨-37610500,-13458200⟩,⟨87460800,123175100⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I254Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I255Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,18⟩,false,3276800⟩,⟨⟨18,20⟩,false,3276800⟩,⟨⟨20,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩],[⟨⟨7,32⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨6,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨5,20⟩,false,0⟩,⟨⟨20,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,21⟩,false,0⟩,⟨⟨21,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨4,12⟩,false,0⟩,⟨⟨12,21⟩,false,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,21⟩,false,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,22⟩,false,0⟩,⟨⟨22,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,23⟩,false,0⟩,⟨⟨23,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,23⟩,false,0⟩,⟨⟨23,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,24⟩,false,0⟩,⟨⟨24,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,24⟩,false,0⟩,⟨⟨24,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,25⟩,false,0⟩,⟨⟨25,36⟩,false,0⟩,⟨⟨36,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I255 : Rows grid tA010W011 10 11 255 256 :=
  rows_single (checked_row grid tA010W011 10 11 255 ⟨1310720000,⟨-96480000,60000⟩,⟨1307100000,1310720000⟩,⟨6745200,31739500⟩,⟨-34686400,-11226600⟩,⟨88114600,123587400⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I255Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B240T242 : Rows grid tA010W011 10 11 240 242 :=
  rows_join (l:=240) (m:=241) (u:=242) rA010W011I240 rA010W011I241
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B242T244 : Rows grid tA010W011 10 11 242 244 :=
  rows_join (l:=242) (m:=243) (u:=244) rA010W011I242 rA010W011I243
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B244T246 : Rows grid tA010W011 10 11 244 246 :=
  rows_join (l:=244) (m:=245) (u:=246) rA010W011I244 rA010W011I245
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B246T248 : Rows grid tA010W011 10 11 246 248 :=
  rows_join (l:=246) (m:=247) (u:=248) rA010W011I246 rA010W011I247
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B248T250 : Rows grid tA010W011 10 11 248 250 :=
  rows_join (l:=248) (m:=249) (u:=250) rA010W011I248 rA010W011I249
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B250T252 : Rows grid tA010W011 10 11 250 252 :=
  rows_join (l:=250) (m:=251) (u:=252) rA010W011I250 rA010W011I251
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B252T254 : Rows grid tA010W011 10 11 252 254 :=
  rows_join (l:=252) (m:=253) (u:=254) rA010W011I252 rA010W011I253
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B254T256 : Rows grid tA010W011 10 11 254 256 :=
  rows_join (l:=254) (m:=255) (u:=256) rA010W011I254 rA010W011I255
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B240T244 : Rows grid tA010W011 10 11 240 244 :=
  rows_join (l:=240) (m:=242) (u:=244) blockA010W011I240B240T242 blockA010W011I240B242T244
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B244T248 : Rows grid tA010W011 10 11 244 248 :=
  rows_join (l:=244) (m:=246) (u:=248) blockA010W011I240B244T246 blockA010W011I240B246T248
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B248T252 : Rows grid tA010W011 10 11 248 252 :=
  rows_join (l:=248) (m:=250) (u:=252) blockA010W011I240B248T250 blockA010W011I240B250T252
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B252T256 : Rows grid tA010W011 10 11 252 256 :=
  rows_join (l:=252) (m:=254) (u:=256) blockA010W011I240B252T254 blockA010W011I240B254T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B240T248 : Rows grid tA010W011 10 11 240 248 :=
  rows_join (l:=240) (m:=244) (u:=248) blockA010W011I240B240T244 blockA010W011I240B244T248
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I240B248T256 : Rows grid tA010W011 10 11 248 256 :=
  rows_join (l:=248) (m:=252) (u:=256) blockA010W011I240B248T252 blockA010W011I240B252T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA010W011I240 : Rows grid tA010W011 10 11 240 256 :=
  rows_join (l:=240) (m:=248) (u:=256) blockA010W011I240B240T248 blockA010W011I240B248T256
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I224Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I224 : Rows grid tA010W011 10 11 224 225 :=
  rows_single (checked_row grid tA010W011 10 11 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-123587400,-87460800⟩,⟨-107585600,-70919800⟩,⟨46194400,78998200⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I224Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I225Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I225 : Rows grid tA010W011 10 11 225 226 :=
  rows_single (checked_row grid tA010W011 10 11 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-122690600,-85996400⟩,⟨-106014300,-69469400⟩,⟨48126400,81337100⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I225Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I226Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I226 : Rows grid tA010W011 10 11 226 227 :=
  rows_single (checked_row grid tA010W011 10 11 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-121497400,-84324800⟩,⟨-104378400,-67977000⟩,⟨50029000,83626600⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I226Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I227Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I227 : Rows grid tA010W011 10 11 227 228 :=
  rows_single (checked_row grid tA010W011 10 11 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-120013500,-82448800⟩,⟨-102681700,-66445400⟩,⟨51900800,85864800⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I227Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I228Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I228 : Rows grid tA010W011 10 11 228 229 :=
  rows_single (checked_row grid tA010W011 10 11 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-118238900,-80375400⟩,⟨-100922300,-64871800⟩,⟨53741800,88051700⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I228Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I229Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I229 : Rows grid tA010W011 10 11 229 230 :=
  rows_single (checked_row grid tA010W011 10 11 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-116179300,-78107400⟩,⟨-99100200,-63260400⟩,⟨55550600,90187300⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I229Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I230Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I230 : Rows grid tA010W011 10 11 230 231 :=
  rows_single (checked_row grid tA010W011 10 11 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-113840400,-75651800⟩,⟨-97221100,-61611200⟩,⟨57325800,92265900⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I230Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I231Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I231 : Rows grid tA010W011 10 11 231 232 :=
  rows_single (checked_row grid tA010W011 10 11 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-111227900,-73012800⟩,⟨-95283100,-59924200⟩,⟨59067400,94291300⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I231Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I232Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I232 : Rows grid tA010W011 10 11 232 233 :=
  rows_single (checked_row grid tA010W011 10 11 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-108347500,-70200200⟩,⟨-93286200,-58200800⟩,⟨60772600,96259700⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I232Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I233Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I233 : Rows grid tA010W011 10 11 233 234 :=
  rows_single (checked_row grid tA010W011 10 11 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-105204900,-67216800⟩,⟨-91234200,-56442400⟩,⟨62440000,98169200⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I233Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I234Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I234 : Rows grid tA010W011 10 11 234 235 :=
  rows_single (checked_row grid tA010W011 10 11 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-101809600,-64071000⟩,⟨-89127100,-54650400⟩,⟨64071000,100019800⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I234Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I235Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I235 : Rows grid tA010W011 10 11 235 236 :=
  rows_single (checked_row grid tA010W011 10 11 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-98169200,-60772600⟩,⟨-86964900,-52826200⟩,⟨65664200,101809600⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I235Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I236Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I236 : Rows grid tA010W011 10 11 236 237 :=
  rows_single (checked_row grid tA010W011 10 11 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-94291300,-57325800⟩,⟨-84751400,-50968400⟩,⟨67216800,103538600⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I236Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I237Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I237 : Rows grid tA010W011 10 11 237 238 :=
  rows_single (checked_row grid tA010W011 10 11 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-90187300,-53741800⟩,⟨-82488500,-49081200⟩,⟨68728800,105204900⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I237Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I238Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I238 : Rows grid tA010W011 10 11 238 239 :=
  rows_single (checked_row grid tA010W011 10 11 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-85864800,-50029000⟩,⟨-80174300,-47164600⟩,⟨70200200,106808500⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I238Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W011I239Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W011I239 : Rows grid tA010W011 10 11 239 240 :=
  rows_single (checked_row grid tA010W011 10 11 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-81337100,-46194400⟩,⟨-77810700,-45218600⟩,⟨71628200,108347500⟩,⟨0,0⟩⟩
    (by rfl) rA010W011I239Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B224T226 : Rows grid tA010W011 10 11 224 226 :=
  rows_join (l:=224) (m:=225) (u:=226) rA010W011I224 rA010W011I225
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B226T228 : Rows grid tA010W011 10 11 226 228 :=
  rows_join (l:=226) (m:=227) (u:=228) rA010W011I226 rA010W011I227
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B228T230 : Rows grid tA010W011 10 11 228 230 :=
  rows_join (l:=228) (m:=229) (u:=230) rA010W011I228 rA010W011I229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B230T232 : Rows grid tA010W011 10 11 230 232 :=
  rows_join (l:=230) (m:=231) (u:=232) rA010W011I230 rA010W011I231
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B232T234 : Rows grid tA010W011 10 11 232 234 :=
  rows_join (l:=232) (m:=233) (u:=234) rA010W011I232 rA010W011I233
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B234T236 : Rows grid tA010W011 10 11 234 236 :=
  rows_join (l:=234) (m:=235) (u:=236) rA010W011I234 rA010W011I235
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B236T238 : Rows grid tA010W011 10 11 236 238 :=
  rows_join (l:=236) (m:=237) (u:=238) rA010W011I236 rA010W011I237
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B238T240 : Rows grid tA010W011 10 11 238 240 :=
  rows_join (l:=238) (m:=239) (u:=240) rA010W011I238 rA010W011I239
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B224T228 : Rows grid tA010W011 10 11 224 228 :=
  rows_join (l:=224) (m:=226) (u:=228) blockA010W011I224B224T226 blockA010W011I224B226T228
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B228T232 : Rows grid tA010W011 10 11 228 232 :=
  rows_join (l:=228) (m:=230) (u:=232) blockA010W011I224B228T230 blockA010W011I224B230T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B232T236 : Rows grid tA010W011 10 11 232 236 :=
  rows_join (l:=232) (m:=234) (u:=236) blockA010W011I224B232T234 blockA010W011I224B234T236
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B236T240 : Rows grid tA010W011 10 11 236 240 :=
  rows_join (l:=236) (m:=238) (u:=240) blockA010W011I224B236T238 blockA010W011I224B238T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B224T232 : Rows grid tA010W011 10 11 224 232 :=
  rows_join (l:=224) (m:=228) (u:=232) blockA010W011I224B224T228 blockA010W011I224B228T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W011I224B232T240 : Rows grid tA010W011 10 11 232 240 :=
  rows_join (l:=232) (m:=236) (u:=240) blockA010W011I224B232T236 blockA010W011I224B236T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA010W011I224 : Rows grid tA010W011 10 11 224 240 :=
  rows_join (l:=224) (m:=232) (u:=240) blockA010W011I224B224T232 blockA010W011I224B232T240
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
private def wordA010W011 : ℕ := 0x2c2b2a2928272523221f1c2a302f2e2d2c2b282726221e2b3332312f2e2d2a292724222d34343331302d2c2a2825222f36353432312f2d2c2927232e3837353432302f2d2a28242f3a38373533322f2d2b2724303a3937353432302e2b2825303c3a38373533312e2c29262e3c3a3a383633312f2c2826303d3b3a383634322f2c28272d3d3c3b393734322f2c2927303e3d3b393735332f2c2927303f3d3b39373533302c29272f3f3e3c3a383532302b292730403e3c3a3835322f2b2a2830403e3c3a383533302c2b2931403e3c3b3836332f2d2c2a31403e3c3a383633302d2b2a31403e3d3b393634302e2c2b31413f3d3b383734302d2c2a30413f3e3b393634302e2c2b30403e3d3b383633302d2c2a2f403f3c3a3835322f2c2b2a2e3f3e3c393735322f2d2b2a2c3f3d3b393634312d2c2b292b3f3c3b393633302c2b2a292a3f3c3a3835322f2b2a2928283e3b393735322f2a292827283c3a383634312d292826252639383635322f2c282725242437353433302d2a2726252322353332302e2b27252423212031302f2e2b29242322211f1f2e2d2c2b2925232221201e1d2b2928272421201f1f1e1c1b26262522201e1d1d1c1b1a1928211f1d1c1b1b1a19191817261e18181717161615151413221e16141413131312121111201c180f0f0f0e0e0e0d0d0d1c1a171209090909080808081714120e0900000000000000191815110e050000000000001e1b1815100a00000000000024201d19140f0500000000002624211e19140b0000000000272523211e19120500000000282725221f1c170d0000000029282623211e1912000000002c292725221f1c160b0000002d2a282623201d19100000002d2b292724221e1a130600002e2d2a2825231f1c160c0000302e2c292624201c17100000312f2d2a2725211d1912000032302e2a2826221e1a14090032302e2b2927231f1b150c0033312f2c2a2624201b170e003432302d2a2724211c18110034322f2d2b2825211d1812043532302e2b2925221e1913083432302f2b2926231e1a150b3533312e2c2926221f1a150c3533302e2b2926231e1b150d3433312e2c2926221f1a150f3533302e2b2926231f1b16103432302d2b2925221f1b161034312f2d2b2825221f1a151433312f2d2a2724211e1a151732302e2c292624211d19161b312f2d2b282623201d19171d302e2c292725221f1c19181d2f2d2b282524211e1a19181c2e2c292725221f1c1918171b2c2a282523211e1b1918171a29282623221f1c1918181718272524211f1d1a18171716182422201f1c1a181716151516211f1d1b1a171616151414141c1a1917161414131312111216151413131312121110100f11111010100f0f0f0e0e0d0d0c0b0b0b0b0b0a0a0a0a09090505050505050505050404040000000000000000000000000300000000000000000000000a0000000000000000000000140f0000000000000000000016130d0000000000000000001815100b00000000000000001a16130e07000000000000001b1814100a000000000000001c1916120c000000000000001e1b18130e060000000000001f1c19141009000000000000201d1a16110b000000000000211e1a17120d00000000000022201c18140d00000000000023201d19150f04000000000024211e1a151006000000000024211e1b161008000000000025221f1b161108000000000026221f1c17110a00000000002623201c18120a00000000002624201c18120b00000000002723211d19130c00000000002624211d19130d00000000002724201d19140d00000000002623211d19140d00000000002624201d19140e00000000002724201d19140e01000000002624211d1a140e03000000002623211d19140e05000000002522201d19140e060000000024211e1c19150f060000000023211f1b18150f070000000023211e1b18130f080000000022201d1a17120f0900000000221f1c1916120e0900000000201e1b1815110e09000000001f1d1a1714100d08000000001e1b1916130f0b07000000001c1a1715120e0a06000000001b191613100c0804000000001a1715120e0a050200000000171513110c0200000000000012100d0b0700000000000000100e0b0903000000000000001816120d07060504040302001b1917130c0b0a08070503001e1b1916110f0d0b090705001f1d1a1714120f0d0b080500201e1b191614110f0c080500211f1c1a181513100c09050023201e1c1a1714100d0904002421201e1b1815120d0900002522211e1b1916120e0a00002624221f1d1916130e0900002826231f1d1a17120e080000282523201e1a17130d070000292623201e1b17130e050000292624211e1a17130e000000292624211e1b17120c000000292724221f1b18120c0000002a2825211f1c17110b0000002a2725221e1b1711090000002a2825221f1b1610070000002a2825221f1a1610040000002b2825221e1a150f000000002a2725211d19150d00000000292724201d18140d00000000292623201d18120b000000002826231f1b171109000000002825221e1a161104000000002724211d1a160f00000000002623201c19140d000000000025231f1c18130c000000000024221e1b171109000000000023211e1a161105000000000022201d18150f000000000000211e1b18130d000000000000201d1a1711090000000000001f1c19150f000000000000001e1b17130b000000000000001c19150f00000000000000001a17120000000000000000001711050000000000000000000f08000000000000000000000a00000000000000000000000400000000000000000000000505050505050505050505040d0d0d0d0d0c0c0c0c0b0b0b131212121211111110100f0f1716161515151414131312131d1b1a19181817171615151522201f1c1b1a1a1918181719272423201e1d1c1c1b1a1a1b29282624211e1e1d1c1b1b1d2d2b292624221f1e1d1d1d1e2f2e2b29262421201f1f1f20312f2d2a282622212020202232312f2c29272422212122233432302d2b292523222222243533312f2c2a272322212426363432302d2b282523222526373533312e2c292624232628383634322f2d2a272422252939363533302d2a272322252a39373633312e2b282423252a3a383634322f2c292522232b3b383634312f2c2925211f2b3b393734322f2c2926211f2b3a38373532302d2a26221d293a383634322f2c2926221e263b383634322f2d2a26221d243a383533312e2c2926221d233a383633312f2c2825211c1a39373532302e2b2925201d16373634312f2d2a2824211b15373534312f2d2a2723201b14363432302e2c2926221e1a123533312f2d2b2825211e19103432302e2c2a2724211d170d33322f2d2b292623201c150a32302f2c2a2825221f1b1203312f2d2a292724221e180f002f2d2c29272623201b140a002e2c2b282624221e181103002c2b282725231f1a140d00002b282725231e1a1610070000272422201c1a17120c00000021201e1d1a171310090000001f1d1c191714110c000000002422201f1c18140e07070706272623221e1a150d0c0c0b0b2c292724201c121111100f0e322f2c27221a16151514131235332e2a251c1918181716143635322c21201e1b1a1a18163735332d2624231f1d1c1b183736332c2a2726231f1e1d1a393632302d2b292722211f1c393634322f2e2b292523211e3a37363432302d2c282523203b3a38373432302e2a2624203e3b3938363332302c2726223f3d3c39373634312e282623403e3d3b393836332e2a282541403e3c3b3a36332f2a28264242403e3c3937342f2b28264442403e3c393734302b29274442413f3c3a3633302c2a284342403e3c3a3734312c2b284442413f3c3a3835312d2b294442403e3d3a3734312d2c294342403e3c3a3735312e2c2943413f3d3b393734312d2b2942413f3d3b393733302d2b2a42403e3d3b383634302d2b2a413f3d3c3a3835332f2d2b2a413f3d3c393735322f2c2a29413f3d3c393734312e2a2827403e3c3b393734312d2927243f3e3c3a393734312d2927243f3e3c3a393634312e2a25223e3c3b39373634312e2a271f3d3c3a39373633312e2a271c3c3c3a38363433302e2b271f3b3a3937363431302d2a271c3a3837363433312e2d2a261b393836353431302e2c2a231b3736343332312e2d2b26202135343231302f2d2b28221f233231312e2c2a282624211e262a292827262423211f1e1b27
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem unpackA010W011 : ∀ i : Fin 256,
    MassBound.row wordA010W011 i.val = (scoresA010W011[i.val]?).getD 0 := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I04 : 7615 ≤ phaseMass grid tA010W011 32 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 32 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I05 : 7615 ≤ phaseMass grid tA010W011 40 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 40 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I06 : 7615 ≤ phaseMass grid tA010W011 48 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 48 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I07 : 7615 ≤ phaseMass grid tA010W011 56 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 56 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I12 : 7615 ≤ phaseMass grid tA010W011 96 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 96 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I13 : 7615 ≤ phaseMass grid tA010W011 104 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 104 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I14 : 7615 ≤ phaseMass grid tA010W011 112 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 112 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I15 : 7615 ≤ phaseMass grid tA010W011 120 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 120 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I20 : 7615 ≤ phaseMass grid tA010W011 160 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 160 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I21 : 7615 ≤ phaseMass grid tA010W011 168 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 168 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I22 : 7615 ≤ phaseMass grid tA010W011 176 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 176 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I23 : 7615 ≤ phaseMass grid tA010W011 184 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 184 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I28 : 7615 ≤ phaseMass grid tA010W011 224 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 224 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I29 : 7615 ≤ phaseMass grid tA010W011 232 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 232 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I30 : 7615 ≤ phaseMass grid tA010W011 240 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 240 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I31 : 7615 ≤ phaseMass grid tA010W011 248 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 248 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I00 : 7615 ≤ phaseMass grid tA010W011 0 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 0 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I01 : 7615 ≤ phaseMass grid tA010W011 8 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 8 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I02 : 7615 ≤ phaseMass grid tA010W011 16 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 16 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I03 : 7615 ≤ phaseMass grid tA010W011 24 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 24 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I08 : 7615 ≤ phaseMass grid tA010W011 64 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 64 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I09 : 7615 ≤ phaseMass grid tA010W011 72 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 72 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I10 : 7615 ≤ phaseMass grid tA010W011 80 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 80 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I11 : 7615 ≤ phaseMass grid tA010W011 88 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 88 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I16 : 7615 ≤ phaseMass grid tA010W011 128 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 128 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I17 : 7615 ≤ phaseMass grid tA010W011 136 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 136 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I18 : 7615 ≤ phaseMass grid tA010W011 144 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 144 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I19 : 7615 ≤ phaseMass grid tA010W011 152 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 152 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I24 : 7615 ≤ phaseMass grid tA010W011 192 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 192 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I25 : 7615 ≤ phaseMass grid tA010W011 200 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 200 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I26 : 7615 ≤ phaseMass grid tA010W011 208 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 208 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA010W011I27 : 7615 ≤ phaseMass grid tA010W011 216 8 := by
  exact MassBound.applyPacked grid scoresA010W011 wordA010W011 unpackA010W011 216 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B000T032 : Rows grid tA010W011 10 11 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA010W011I000 blockA010W011I016
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B032T064 : Rows grid tA010W011 10 11 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA010W011I032 blockA010W011I048
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B064T096 : Rows grid tA010W011 10 11 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA010W011I064 blockA010W011I080
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B096T128 : Rows grid tA010W011 10 11 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA010W011I096 blockA010W011I112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B128T160 : Rows grid tA010W011 10 11 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA010W011I128 blockA010W011I144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B160T192 : Rows grid tA010W011 10 11 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA010W011I160 blockA010W011I176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B192T224 : Rows grid tA010W011 10 11 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA010W011I192 blockA010W011I208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B224T256 : Rows grid tA010W011 10 11 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA010W011I224 blockA010W011I240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B000T064 : Rows grid tA010W011 10 11 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA010W011B000T032 rowsA010W011B032T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B064T128 : Rows grid tA010W011 10 11 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA010W011B064T096 rowsA010W011B096T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B128T192 : Rows grid tA010W011 10 11 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA010W011B128T160 rowsA010W011B160T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B192T256 : Rows grid tA010W011 10 11 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA010W011B192T224 rowsA010W011B224T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B000T128 : Rows grid tA010W011 10 11 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA010W011B000T064 rowsA010W011B064T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA010W011B128T256 : Rows grid tA010W011 10 11 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA010W011B128T192 rowsA010W011B192T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem rowsA010W011 : Rows grid tA010W011 10 11 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA010W011B000T128 rowsA010W011B128T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem allMassA010W011 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA010W011 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA010W011I00
  · exact massA010W011I01
  · exact massA010W011I02
  · exact massA010W011I03
  · exact massA010W011I04
  · exact massA010W011I05
  · exact massA010W011I06
  · exact massA010W011I07
  · exact massA010W011I08
  · exact massA010W011I09
  · exact massA010W011I10
  · exact massA010W011I11
  · exact massA010W011I12
  · exact massA010W011I13
  · exact massA010W011I14
  · exact massA010W011I15
  · exact massA010W011I16
  · exact massA010W011I17
  · exact massA010W011I18
  · exact massA010W011I19
  · exact massA010W011I20
  · exact massA010W011I21
  · exact massA010W011I22
  · exact massA010W011I23
  · exact massA010W011I24
  · exact massA010W011I25
  · exact massA010W011I26
  · exact massA010W011I27
  · exact massA010W011I28
  · exact massA010W011I29
  · exact massA010W011I30
  · exact massA010W011I31
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem leafA010W011 : Covered grid 7615 10 11 :=
  .leaf 10 11 (by decide) tA010W011 (by decide) (by decide) rowsA010W011
    32 8 (by decide) (by decide) allMassA010W011
end EHP.Certificates.SexticProjectedPhase.F350_475
end
