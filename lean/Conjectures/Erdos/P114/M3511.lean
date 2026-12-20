import Conjectures.Erdos.P114.M3241
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I016Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I016 : Rows grid tA015W006 15 6 16 17 :=
  rows_single (checked_row grid tA015W006 15 6 16 ⟨1310720000,⟨1210880000,1244620000⟩,⟨411080000,501640000⟩,⟨124285100,157072500⟩,⟨20276800,40891500⟩,⟨146645700,175343400⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I016Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I017Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I017 : Rows grid tA015W006 15 6 17 18 :=
  rows_single (checked_row grid tA015W006 15 6 17 ⟨1310720000,⟨1244500000,1271480000⟩,⟨318400000,411200000⟩,⟨128319300,160882200⟩,⟨23936100,45103500⟩,⟨145746400,174706200⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I017Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I018Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I018 : Rows grid tA015W006 15 6 18 19 :=
  rows_single (checked_row grid tA015W006 15 6 18 ⟨1310720000,⟨1271360000,1291480000⟩,⟨224020000,318520000⟩,⟨132045300,164303100⟩,⟨27581600,49291200⟩,⟨144759700,173963700⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I018Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I019Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I019 : Rows grid tA015W006 15 6 19 20 :=
  rows_single (checked_row grid tA015W006 15 6 19 ⟨1310720000,⟨1291360000,1304460000⟩,⟨128400000,224140000⟩,⟨135451600,167329800⟩,⟨31211000,53446500⟩,⟨143685600,173118600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I019Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I020Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I020 : Rows grid tA015W006 15 6 20 21 :=
  rows_single (checked_row grid tA015W006 15 6 20 ⟨1310720000,⟨1304340000,1310380000⟩,⟨32100000,128520000⟩,⟨138533600,169951500⟩,⟨34819700,57569400⟩,⟨142526400,172165500⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I020Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I021Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I021 : Rows grid tA015W006 15 6 21 22 :=
  rows_single (checked_row grid tA015W006 15 6 21 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-64360000,32220000⟩,⟨141279800,172165500⟩,⟨38407700,61657200⟩,⟨141279800,171109800⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I021Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I022Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I022 : Rows grid tA015W006 15 6 22 23 :=
  rows_single (checked_row grid tA015W006 15 6 22 ⟨1310720000,⟨1300800000,1309200000⟩,⟨-160500000,-64240000⟩,⟨143685600,173963700⟩,⟨41975000,65709900⟩,⟨139948100,169951500⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I022Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I023Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I023 : Rows grid tA015W006 15 6 23 24 :=
  rows_single (checked_row grid tA015W006 15 6 23 ⟨1310720000,⟨1285460000,1300920000⟩,⟨-255760000,-160380000⟩,⟨145746400,175343400⟩,⟨45514700,69722100⟩,⟨138533600,168690600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I023Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I024Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I024 : Rows grid tA015W006 15 6 24 25 :=
  rows_single (checked_row grid tA015W006 15 6 24 ⟨1310720000,⟨1263180000,1285580000⟩,⟨-349640000,-255640000⟩,⟨147457600,176301900⟩,⟨49026800,73693800⟩,⟨137034000,167329800⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I024Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I025Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I025 : Rows grid tA015W006 15 6 25 26 :=
  rows_single (checked_row grid tA015W006 15 6 25 ⟨1310720000,⟨1234040000,1263300000⟩,⟨-441620000,-349520000⟩,⟨148810000,176833800⟩,⟨52509000,77619600⟩,⟨135451600,165866400⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I025Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I026Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I026 : Rows grid tA015W006 15 6 26 27 :=
  rows_single (checked_row grid tA015W006 15 6 26 ⟨1310720000,⟨1198200000,1234160000⟩,⟨-531200000,-441500000⟩,⟨149805900,176947200⟩,⟨55961300,81496800⟩,⟨133788700,164303100⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I026Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I027Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I027 : Rows grid tA015W006 15 6 27 28 :=
  rows_single (checked_row grid tA015W006 15 6 27 ⟨1310720000,⟨1155880000,1198320000⟩,⟨-617920000,-531080000⟩,⟨150440700,176947200⟩,⟨59379100,85328100⟩,⟨132045300,162642600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I027Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I028Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I028 : Rows grid tA015W006 15 6 28 29 :=
  rows_single (checked_row grid tA015W006 15 6 28 ⟨1310720000,⟨1107300000,1156000000⟩,⟨-701280000,-617800000⟩,⟨149805900,176947200⟩,⟨62762400,89105400⟩,⟨130221400,160882200⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I028Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I029Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I029 : Rows grid tA015W006 15 6 29 30 :=
  rows_single (checked_row grid tA015W006 15 6 29 ⟨1310720000,⟨1052720000,1107420000⟩,⟨-780840000,-701160000⟩,⟨148810000,176833800⟩,⟨66106600,92831400⟩,⟨128319300,159024600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I029Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I030Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I030 : Rows grid tA015W006 15 6 30 31 :=
  rows_single (checked_row grid tA015W006 15 6 30 ⟨1310720000,⟨992420000,1052840000⟩,⟨-856180000,-780720000⟩,⟨147457600,176301900⟩,⟨69409400,96500700⟩,⟨126339000,157072500⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I030Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I031Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I031 : Rows grid tA015W006 15 6 31 32 :=
  rows_single (checked_row grid tA015W006 15 6 31 ⟨1310720000,⟨926740000,992540000⟩,⟨-926860000,-856060000⟩,⟨145746400,175343400⟩,⟨72673100,100110600⟩,⟨124285100,155025900⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I031Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B016T018 : Rows grid tA015W006 15 6 16 18 :=
  rows_join (l:=16) (m:=17) (u:=18) rA015W006I016 rA015W006I017
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B018T020 : Rows grid tA015W006 15 6 18 20 :=
  rows_join (l:=18) (m:=19) (u:=20) rA015W006I018 rA015W006I019
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B020T022 : Rows grid tA015W006 15 6 20 22 :=
  rows_join (l:=20) (m:=21) (u:=22) rA015W006I020 rA015W006I021
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B022T024 : Rows grid tA015W006 15 6 22 24 :=
  rows_join (l:=22) (m:=23) (u:=24) rA015W006I022 rA015W006I023
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B024T026 : Rows grid tA015W006 15 6 24 26 :=
  rows_join (l:=24) (m:=25) (u:=26) rA015W006I024 rA015W006I025
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B026T028 : Rows grid tA015W006 15 6 26 28 :=
  rows_join (l:=26) (m:=27) (u:=28) rA015W006I026 rA015W006I027
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B028T030 : Rows grid tA015W006 15 6 28 30 :=
  rows_join (l:=28) (m:=29) (u:=30) rA015W006I028 rA015W006I029
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B030T032 : Rows grid tA015W006 15 6 30 32 :=
  rows_join (l:=30) (m:=31) (u:=32) rA015W006I030 rA015W006I031
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B016T020 : Rows grid tA015W006 15 6 16 20 :=
  rows_join (l:=16) (m:=18) (u:=20) blockA015W006I016B016T018 blockA015W006I016B018T020
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B020T024 : Rows grid tA015W006 15 6 20 24 :=
  rows_join (l:=20) (m:=22) (u:=24) blockA015W006I016B020T022 blockA015W006I016B022T024
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B024T028 : Rows grid tA015W006 15 6 24 28 :=
  rows_join (l:=24) (m:=26) (u:=28) blockA015W006I016B024T026 blockA015W006I016B026T028
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B028T032 : Rows grid tA015W006 15 6 28 32 :=
  rows_join (l:=28) (m:=30) (u:=32) blockA015W006I016B028T030 blockA015W006I016B030T032
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B016T024 : Rows grid tA015W006 15 6 16 24 :=
  rows_join (l:=16) (m:=20) (u:=24) blockA015W006I016B016T020 blockA015W006I016B020T024
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I016B024T032 : Rows grid tA015W006 15 6 24 32 :=
  rows_join (l:=24) (m:=28) (u:=32) blockA015W006I016B024T028 blockA015W006I016B028T032
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA015W006I016 : Rows grid tA015W006 15 6 16 32 :=
  rows_join (l:=16) (m:=24) (u:=32) blockA015W006I016B016T024 blockA015W006I016B024T032
end EHP.Certificates.SexticProjectedPhase.F575_675
end
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I048Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨14,31⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨10,22⟩,false,0⟩,⟨⟨22,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨8,22⟩,false,0⟩,⟨⟨22,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨5,21⟩,false,0⟩,⟨⟨21,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,21⟩,false,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I048 : Rows grid tA015W006 15 6 48 49 :=
  rows_single (checked_row grid tA015W006 15 6 48 ⟨1310720000,⟨-589360000,-501520000⟩,⟨-1211000000,-1170700000⟩,⟨69409400,100110600⟩,⟨119949600,150651900⟩,⟨79064800,107149500⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I048Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I049Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨19,20⟩,false,3276800⟩,⟨⟨20,21⟩,false,3276800⟩,⟨⟨21,23⟩,false,3276800⟩,⟨⟨23,25⟩,false,3276800⟩,⟨⟨25,28⟩,false,3276800⟩],[⟨⟨12,32⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨8,21⟩,false,0⟩,⟨⟨21,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨6,21⟩,false,0⟩,⟨⟨21,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I049 : Rows grid tA015W006 15 6 49 50 :=
  rows_single (checked_row grid tA015W006 15 6 49 ⟨1310720000,⟨-673900000,-589240000⟩,⟨-1170820000,-1124180000⟩,⟨62762400,92831400⟩,⟨122155300,152884800⟩,⟨75890800,103661100⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I049Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I050Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,22⟩,false,3276800⟩,⟨⟨22,25⟩,false,3276800⟩,⟨⟨25,29⟩,false,3276800⟩],[⟨⟨10,33⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨7,21⟩,false,0⟩,⟨⟨21,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨4,20⟩,false,0⟩,⟨⟨20,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I050 : Rows grid tA015W006 15 6 50 51 :=
  rows_single (checked_row grid tA015W006 15 6 50 ⟨1310720000,⟨-754780000,-673780000⟩,⟨-1124300000,-1071560000⟩,⟨55961300,85328100⟩,⟨124285100,155025900⟩,⟨72673100,100110600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I050Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I051Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,18⟩,false,3276800⟩,⟨⟨18,22⟩,false,3276800⟩,⟨⟨22,30⟩,false,3276800⟩],[⟨⟨8,33⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨5,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,20⟩,false,0⟩,⟨⟨20,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I051 : Rows grid tA015W006 15 6 51 52 :=
  rows_single (checked_row grid tA015W006 15 6 51 ⟨1310720000,⟨-831560000,-754660000⟩,⟨-1071680000,-1013140000⟩,⟨49026800,77619600⟩,⟨126339000,157072500⟩,⟨69409400,96500700⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I051Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I052Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,21⟩,false,3276800⟩,⟨⟨21,31⟩,false,3276800⟩],[⟨⟨7,33⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I052 : Rows grid tA015W006 15 6 52 53 :=
  rows_single (checked_row grid tA015W006 15 6 52 ⟨1310720000,⟨-903840000,-831440000⟩,⟨-1013260000,-949220000⟩,⟨41975000,69722100⟩,⟨128319300,159024600⟩,⟨66106600,92831400⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I052Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I053Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,false,3276800⟩,⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,16⟩,false,3276800⟩,⟨⟨16,21⟩,false,3276800⟩,⟨⟨21,31⟩,false,3276800⟩],[⟨⟨6,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨19,20⟩,false,6553600⟩,⟨⟨20,21⟩,false,6553600⟩,⟨⟨21,23⟩,false,6553600⟩,⟨⟨23,25⟩,false,6553600⟩,⟨⟨25,26⟩,false,6553600⟩,⟨⟨26,27⟩,false,6553600⟩],[⟨⟨3,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I053 : Rows grid tA015W006 15 6 53 54 :=
  rows_single (checked_row grid tA015W006 15 6 53 ⟨1310720000,⟨-971220000,-903720000⟩,⟨-949340000,-880160000⟩,⟨34819700,61657200⟩,⟨130221400,160882200⟩,⟨62762400,89105400⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I053Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I054Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨10,11⟩,false,3276800⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,15⟩,false,3276800⟩,⟨⟨15,20⟩,false,3276800⟩,⟨⟨20,31⟩,false,3276800⟩],[⟨⟨5,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨17,18⟩,false,6553600⟩,⟨⟨18,19⟩,false,6553600⟩,⟨⟨19,20⟩,false,6553600⟩,⟨⟨20,22⟩,false,6553600⟩,⟨⟨22,25⟩,false,6553600⟩,⟨⟨25,26⟩,false,6553600⟩,⟨⟨26,28⟩,false,6553600⟩],[⟨⟨2,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I054 : Rows grid tA015W006 15 6 54 55 :=
  rows_single (checked_row grid tA015W006 15 6 54 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨-880280000,-806320000⟩,⟨27581600,53446500⟩,⟨132045300,162642600⟩,⟨59379100,85328100⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I054Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I055Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,14⟩,false,3276800⟩,⟨⟨14,20⟩,false,3276800⟩,⟨⟨20,32⟩,false,3276800⟩],[⟨⟨4,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨16,17⟩,false,6553600⟩,⟨⟨17,19⟩,false,6553600⟩,⟨⟨19,22⟩,false,6553600⟩,⟨⟨22,25⟩,false,6553600⟩,⟨⟨25,28⟩,false,6553600⟩],[⟨⟨1,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I055 : Rows grid tA015W006 15 6 55 56 :=
  rows_single (checked_row grid tA015W006 15 6 55 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨-806440000,-728120000⟩,⟨20276800,45103500⟩,⟨133788700,164303100⟩,⟨55961300,81496800⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I055Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I056Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,13⟩,true,0⟩,⟨⟨13,19⟩,false,3276800⟩,⟨⟨19,32⟩,false,3276800⟩],[⟨⟨3,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,6553600⟩,⟨⟨18,20⟩,false,6553600⟩,⟨⟨20,24⟩,false,6553600⟩,⟨⟨24,26⟩,false,6553600⟩,⟨⟨26,29⟩,false,6553600⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I056 : Rows grid tA015W006 15 6 56 57 :=
  rows_single (checked_row grid tA015W006 15 6 56 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨-728240000,-645980000⟩,⟨12923700,36655200⟩,⟨135451600,165866400⟩,⟨52509000,77619600⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I056Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I057Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩,⟨⟨12,19⟩,false,3276800⟩,⟨⟨19,32⟩,false,3276800⟩],[⟨⟨2,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,24⟩,false,6553600⟩,⟨⟨24,29⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,35⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I057 : Rows grid tA015W006 15 6 57 58 :=
  rows_single (checked_row grid tA015W006 15 6 57 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨-646100000,-560340000⟩,⟨5540700,28115100⟩,⟨137034000,167329800⟩,⟨49026800,73693800⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I057Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I058Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,14⟩,true,0⟩,⟨⟨14,18⟩,true,0⟩,⟨⟨18,32⟩,false,3276800⟩],[⟨⟨1,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,24⟩,false,6553600⟩,⟨⟨24,29⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I058 : Rows grid tA015W006 15 6 58 59 :=
  rows_single (checked_row grid tA015W006 15 6 58 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨-560460000,-471660000⟩,⟨-2178900,19510200⟩,⟨138533600,168690600⟩,⟨45514700,69722100⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I058Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I059Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨4,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,14⟩,true,0⟩,⟨⟨14,18⟩,true,0⟩,⟨⟨18,32⟩,false,3276800⟩],[⟨⟨1,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,29⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,44⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I059 : Rows grid tA015W006 15 6 59 60 :=
  rows_single (checked_row grid tA015W006 15 6 59 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨-471780000,-380420000⟩,⟨-10856700,10856700⟩,⟨139948100,169951500⟩,⟨41975000,65709900⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I059Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I060Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨4,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,17⟩,true,0⟩,⟨⟨17,31⟩,false,3276800⟩],[⟨⟨1,33⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,29⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I060 : Rows grid tA015W006 15 6 60 61 :=
  rows_single (checked_row grid tA015W006 15 6 60 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨-380540000,-287120000⟩,⟨-19510200,2178900⟩,⟨141279800,171109800⟩,⟨38407700,61657200⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I060Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I061Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩,⟨⟨15,23⟩,false,3276800⟩,⟨⟨23,31⟩,false,3276800⟩],[⟨⟨0,33⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩,⟨⟨17,22⟩,true,0⟩,⟨⟨22,28⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I061 : Rows grid tA015W006 15 6 61 62 :=
  rows_single (checked_row grid tA015W006 15 6 61 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨-287240000,-192260000⟩,⟨-28115100,-5540700⟩,⟨142526400,172165500⟩,⟨34819700,57569400⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I061Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I062Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,3276800⟩],[⟨⟨0,32⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,6553600⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I062 : Rows grid tA015W006 15 6 62 63 :=
  rows_single (checked_row grid tA015W006 15 6 62 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨-192380000,-96360000⟩,⟨-36655200,-12923700⟩,⟨143685600,173118600⟩,⟨31211000,53446500⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I062Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA015W006I063Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,3276800⟩],[⟨⟨0,32⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,34⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA015W006I063 : Rows grid tA015W006 15 6 63 64 :=
  rows_single (checked_row grid tA015W006 15 6 63 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-96480000,60000⟩,⟨-45103500,-20276800⟩,⟨144759700,173963700⟩,⟨27581600,49291200⟩,⟨0,0⟩⟩
    (by rfl) rA015W006I063Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B048T050 : Rows grid tA015W006 15 6 48 50 :=
  rows_join (l:=48) (m:=49) (u:=50) rA015W006I048 rA015W006I049
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B050T052 : Rows grid tA015W006 15 6 50 52 :=
  rows_join (l:=50) (m:=51) (u:=52) rA015W006I050 rA015W006I051
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B052T054 : Rows grid tA015W006 15 6 52 54 :=
  rows_join (l:=52) (m:=53) (u:=54) rA015W006I052 rA015W006I053
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B054T056 : Rows grid tA015W006 15 6 54 56 :=
  rows_join (l:=54) (m:=55) (u:=56) rA015W006I054 rA015W006I055
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B056T058 : Rows grid tA015W006 15 6 56 58 :=
  rows_join (l:=56) (m:=57) (u:=58) rA015W006I056 rA015W006I057
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B058T060 : Rows grid tA015W006 15 6 58 60 :=
  rows_join (l:=58) (m:=59) (u:=60) rA015W006I058 rA015W006I059
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B060T062 : Rows grid tA015W006 15 6 60 62 :=
  rows_join (l:=60) (m:=61) (u:=62) rA015W006I060 rA015W006I061
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B062T064 : Rows grid tA015W006 15 6 62 64 :=
  rows_join (l:=62) (m:=63) (u:=64) rA015W006I062 rA015W006I063
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B048T052 : Rows grid tA015W006 15 6 48 52 :=
  rows_join (l:=48) (m:=50) (u:=52) blockA015W006I048B048T050 blockA015W006I048B050T052
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B052T056 : Rows grid tA015W006 15 6 52 56 :=
  rows_join (l:=52) (m:=54) (u:=56) blockA015W006I048B052T054 blockA015W006I048B054T056
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B056T060 : Rows grid tA015W006 15 6 56 60 :=
  rows_join (l:=56) (m:=58) (u:=60) blockA015W006I048B056T058 blockA015W006I048B058T060
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B060T064 : Rows grid tA015W006 15 6 60 64 :=
  rows_join (l:=60) (m:=62) (u:=64) blockA015W006I048B060T062 blockA015W006I048B062T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B048T056 : Rows grid tA015W006 15 6 48 56 :=
  rows_join (l:=48) (m:=52) (u:=56) blockA015W006I048B048T052 blockA015W006I048B052T056
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA015W006I048B056T064 : Rows grid tA015W006 15 6 56 64 :=
  rows_join (l:=56) (m:=60) (u:=64) blockA015W006I048B056T060 blockA015W006I048B060T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA015W006I048 : Rows grid tA015W006 15 6 48 64 :=
  rows_join (l:=48) (m:=56) (u:=64) blockA015W006I048B048T056 blockA015W006I048B056T064
end EHP.Certificates.SexticProjectedPhase.F575_675
end
