import Conjectures.Erdos.P114.M3995
import Conjectures.Erdos.P114.M3251
import Conjectures.Erdos.P114.M4135
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,20⟩,false,3276800⟩],[⟨⟨6,24⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨3,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I192 : Rows grid tA021W005 21 5 192 193 :=
  rows_single (checked_row grid tA021W005 21 5 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-70767000,-45087300⟩,⟨-191295000,-168007500⟩,⟨-61680000,-40875300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨7,23⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨1,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I193 : Rows grid tA021W005 21 5 193 194 :=
  rows_single (checked_row grid tA021W005 21 5 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-79680000,-53430300⟩,⟨-192354000,-169319700⟩,⟨-57081000,-36639000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨9,23⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨5,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I194 : Rows grid tA021W005 21 5 194 195 :=
  rows_single (checked_row grid tA021W005 21 5 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-88404000,-61641000⟩,⟨-193293000,-170529300⟩,⟨-52446000,-32378400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨11,22⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨7,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨4,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I195 : Rows grid tA021W005 21 5 195 196 :=
  rows_single (checked_row grid tA021W005 21 5 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-96915000,-69705900⟩,⟨-194118000,-171633600⟩,⟨-47778000,-28098900⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨14,20⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨8,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨5,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I196 : Rows grid tA021W005 21 5 196 197 :=
  rows_single (checked_row grid tA021W005 21 5 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-105192000,-77603400⟩,⟨-194826000,-172638000⟩,⟨-43086000,-23803200⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨10,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨6,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨1,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I197 : Rows grid tA021W005 21 5 197 198 :=
  rows_single (checked_row grid tA021W005 21 5 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-113217000,-85311900⟩,⟨-195417000,-173537100⟩,⟨-38364000,-19494000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨12,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨8,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨5,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I198 : Rows grid tA021W005 21 5 198 199 :=
  rows_single (checked_row grid tA021W005 21 5 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-120966000,-92815200⟩,⟨-195891000,-174333600⟩,⟨-33621000,-15171300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨10,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨6,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I199 : Rows grid tA021W005 21 5 199 200 :=
  rows_single (checked_row grid tA021W005 21 5 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-128427000,-100094400⟩,⟨-196245000,-175022100⟩,⟨-28857000,-10840500⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨12,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨8,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I200 : Rows grid tA021W005 21 5 200 201 :=
  rows_single (checked_row grid tA021W005 21 5 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-135576000,-107133300⟩,⟨-196482000,-175608000⟩,⟨-24075000,-6504300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨6,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I201 : Rows grid tA021W005 21 5 201 202 :=
  rows_single (checked_row grid tA021W005 21 5 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-142401000,-113915700⟩,⟨-196602000,-176085900⟩,⟨-19278000,-2162700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨5,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,10⟩,false,0⟩,⟨⟨10,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I202 : Rows grid tA021W005 21 5 202 203 :=
  rows_single (checked_row grid tA021W005 21 5 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-148881000,-120420000⟩,⟨-196608000,-176458500⟩,⟨-14472000,2421000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨7,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I203 : Rows grid tA021W005 21 5 203 204 :=
  rows_single (checked_row grid tA021W005 21 5 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-155004000,-126638100⟩,⟨-196608000,-176725800⟩,⟨-9654000,7245000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨1,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I204 : Rows grid tA021W005 21 5 204 205 :=
  rows_single (checked_row grid tA021W005 21 5 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-160752000,-132548400⟩,⟨-196608000,-176604300⟩,⟨-4833000,12063000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I205 : Rows grid tA021W005 21 5 205 206 :=
  rows_single (checked_row grid tA021W005 21 5 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-166113000,-138140100⟩,⟨-196608000,-176285700⟩,⟨-9000,16875000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨6,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I206 : Rows grid tA021W005 21 5 206 207 :=
  rows_single (checked_row grid tA021W005 21 5 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-171075000,-143399700⟩,⟨-196557000,-175859100⟩,⟨4333500,21678000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨6,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,20⟩,false,0⟩,⟨⟨20,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I207 : Rows grid tA021W005 21 5 207 208 :=
  rows_single (checked_row grid tA021W005 21 5 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-175623000,-148311000⟩,⟨-196380000,-175327200⟩,⟨8672400,26466000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B192T194 : Rows grid tA021W005 21 5 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA021W005I192 rA021W005I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B194T196 : Rows grid tA021W005 21 5 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA021W005I194 rA021W005I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B196T198 : Rows grid tA021W005 21 5 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA021W005I196 rA021W005I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B198T200 : Rows grid tA021W005 21 5 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA021W005I198 rA021W005I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B200T202 : Rows grid tA021W005 21 5 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA021W005I200 rA021W005I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B202T204 : Rows grid tA021W005 21 5 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA021W005I202 rA021W005I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B204T206 : Rows grid tA021W005 21 5 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA021W005I204 rA021W005I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B206T208 : Rows grid tA021W005 21 5 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA021W005I206 rA021W005I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B192T196 : Rows grid tA021W005 21 5 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA021W005I192B192T194 blockA021W005I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B196T200 : Rows grid tA021W005 21 5 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA021W005I192B196T198 blockA021W005I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B200T204 : Rows grid tA021W005 21 5 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA021W005I192B200T202 blockA021W005I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B204T208 : Rows grid tA021W005 21 5 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA021W005I192B204T206 blockA021W005I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B192T200 : Rows grid tA021W005 21 5 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA021W005I192B192T196 blockA021W005I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I192B200T208 : Rows grid tA021W005 21 5 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA021W005I192B200T204 blockA021W005I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W005I192 : Rows grid tA021W005 21 5 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA021W005I192B192T200 blockA021W005I192B200T208
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I224Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I224 : Rows grid tA021W005 21 5 224 225 :=
  rows_single (checked_row grid tA021W005 21 5 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-190122000,-165080700⟩,⟨-175623000,-150635700⟩,⟨79547400,103146000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I224Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I225Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I225 : Rows grid tA021W005 21 5 225 226 :=
  rows_single (checked_row grid tA021W005 21 5 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-187434000,-161757000⟩,⟨-173400000,-148311000⟩,⟨83403000,107223000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I225Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I226Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I226 : Rows grid tA021W005 21 5 226 227 :=
  rows_single (checked_row grid tA021W005 21 5 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-184296000,-158044500⟩,⟨-171075000,-145899900⟩,⟨87207300,111234000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I226Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I227Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I227 : Rows grid tA021W005 21 5 227 228 :=
  rows_single (checked_row grid tA021W005 21 5 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-180714000,-153951300⟩,⟨-168645000,-143399700⟩,⟨90960300,115179000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I227Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I228Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I228 : Rows grid tA021W005 21 5 228 229 :=
  rows_single (checked_row grid tA021W005 21 5 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-176694000,-149485500⟩,⟨-166113000,-140810400⟩,⟨94656600,119055000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I228Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I229Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I229 : Rows grid tA021W005 21 5 229 230 :=
  rows_single (checked_row grid tA021W005 21 5 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-172251000,-144660600⟩,⟨-163482000,-138140100⟩,⟨98296200,122859000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I229Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I230Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I230 : Rows grid tA021W005 21 5 230 231 :=
  rows_single (checked_row grid tA021W005 21 5 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-167391000,-139487400⟩,⟨-160752000,-135386100⟩,⟨101879100,126591000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I230Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I231Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I231 : Rows grid tA021W005 21 5 231 232 :=
  rows_single (checked_row grid tA021W005 21 5 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-162129000,-133976700⟩,⟨-157926000,-132548400⟩,⟨105397200,130245000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I231Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I232Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I232 : Rows grid tA021W005 21 5 232 233 :=
  rows_single (checked_row grid tA021W005 21 5 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-156474000,-128144700⟩,⟨-155004000,-129632400⟩,⟨108853200,133818000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I232Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I233Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I233 : Rows grid tA021W005 21 5 233 234 :=
  rows_single (checked_row grid tA021W005 21 5 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-150447000,-122002200⟩,⟨-151989000,-126638100⟩,⟨112244400,137313000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I233Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I234Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,21⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I234 : Rows grid tA021W005 21 5 234 235 :=
  rows_single (checked_row grid tA021W005 21 5 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-144054000,-115568100⟩,⟨-148881000,-123565500⟩,⟨115568100,140727000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I234Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I235Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,45⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I235 : Rows grid tA021W005 21 5 235 236 :=
  rows_single (checked_row grid tA021W005 21 5 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-137313000,-108853200⟩,⟨-145683000,-120420000⟩,⟨118821600,144054000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I235Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I236Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,20⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I236 : Rows grid tA021W005 21 5 236 237 :=
  rows_single (checked_row grid tA021W005 21 5 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-130245000,-101879100⟩,⟨-142401000,-117204300⟩,⟨122002200,147294000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I236Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I237Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,37⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,38⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I237 : Rows grid tA021W005 21 5 237 238 :=
  rows_single (checked_row grid tA021W005 21 5 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-122859000,-94656600⟩,⟨-139029000,-113915700⟩,⟨125109900,150447000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I237Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I238Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,3276800⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,38⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I238 : Rows grid tA021W005 21 5 238 239 :=
  rows_single (checked_row grid tA021W005 21 5 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-115179000,-87207300⟩,⟨-135576000,-110556900⟩,⟨128144700,153507000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I238Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I239Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,37⟩,false,3276800⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,6553600⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,48⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I239 : Rows grid tA021W005 21 5 239 240 :=
  rows_single (checked_row grid tA021W005 21 5 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-107223000,-79547400⟩,⟨-132042000,-107133300⟩,⟨131098500,156474000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I239Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B224T226 : Rows grid tA021W005 21 5 224 226 :=
  rows_join (l:=224) (m:=225) (u:=226) rA021W005I224 rA021W005I225
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B226T228 : Rows grid tA021W005 21 5 226 228 :=
  rows_join (l:=226) (m:=227) (u:=228) rA021W005I226 rA021W005I227
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B228T230 : Rows grid tA021W005 21 5 228 230 :=
  rows_join (l:=228) (m:=229) (u:=230) rA021W005I228 rA021W005I229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B230T232 : Rows grid tA021W005 21 5 230 232 :=
  rows_join (l:=230) (m:=231) (u:=232) rA021W005I230 rA021W005I231
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B232T234 : Rows grid tA021W005 21 5 232 234 :=
  rows_join (l:=232) (m:=233) (u:=234) rA021W005I232 rA021W005I233
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B234T236 : Rows grid tA021W005 21 5 234 236 :=
  rows_join (l:=234) (m:=235) (u:=236) rA021W005I234 rA021W005I235
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B236T238 : Rows grid tA021W005 21 5 236 238 :=
  rows_join (l:=236) (m:=237) (u:=238) rA021W005I236 rA021W005I237
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B238T240 : Rows grid tA021W005 21 5 238 240 :=
  rows_join (l:=238) (m:=239) (u:=240) rA021W005I238 rA021W005I239
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B224T228 : Rows grid tA021W005 21 5 224 228 :=
  rows_join (l:=224) (m:=226) (u:=228) blockA021W005I224B224T226 blockA021W005I224B226T228
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B228T232 : Rows grid tA021W005 21 5 228 232 :=
  rows_join (l:=228) (m:=230) (u:=232) blockA021W005I224B228T230 blockA021W005I224B230T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B232T236 : Rows grid tA021W005 21 5 232 236 :=
  rows_join (l:=232) (m:=234) (u:=236) blockA021W005I224B232T234 blockA021W005I224B234T236
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B236T240 : Rows grid tA021W005 21 5 236 240 :=
  rows_join (l:=236) (m:=238) (u:=240) blockA021W005I224B236T238 blockA021W005I224B238T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B224T232 : Rows grid tA021W005 21 5 224 232 :=
  rows_join (l:=224) (m:=228) (u:=232) blockA021W005I224B224T228 blockA021W005I224B228T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I224B232T240 : Rows grid tA021W005 21 5 232 240 :=
  rows_join (l:=232) (m:=236) (u:=240) blockA021W005I224B232T236 blockA021W005I224B236T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W005I224 : Rows grid tA021W005 21 5 224 240 :=
  rows_join (l:=224) (m:=232) (u:=240) blockA021W005I224B224T232 blockA021W005I224B232T240
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
private def wordA021W005 : ℕ := 0x3332312f2e2e2d343b40424337363534343230393f434547393837353534323c4446494a3c3a39373735343f44494c4c3c3c3b3938373540464a4d4f3e3e3c3b39373742474b4d50403e3e3c3a393742484a4e5241403e3c3c3a38404749505542413f3e3c3b393f454d53574341403f3d3b393d465156564343413f3d3c3a384b515455454341403e3c39394c525454454342403e3d3b3a4d515253454442403f3c3b40494f5051464442413f3d3c454b4e4f50464443413e3d3d474a4b4d4e464443403e3e3d48494a4b4c464543403f3e3d4749494a4a464542403f3e3e4648484949464442413f3e404647484949464443403f3f434546484849464442403f3e4044464747474643423f3f3e3e43444545454543413e3e3d3c42434343454442403e3e3d3c404141434344413f3d3d3c3b3e3f40414142403d3c3b3b3a3c3d3e3f3f413f3c3b3a3a393a3b3c3d3d403d3b3939383837393a3b3b3e3b393737363635373838393d3a363635353434343636373a3835353433333232333434383533323231303030303131343130302f2f2e2e2d2e2e2f312e2e2d2d2c2c2b2b2b2c2c2c2b2b2a2a292928282828292928282727272625252525252424232323222221212121221f1f1f1f1e1e1e1d1d1e1d1e1a1a1a1a1919191918181919151414141414141313131314140c0c0b0b0b0b0b0b0b0b0c0e0900000000000000000000120f0900000000000000000016130e0800000000000000001917130e05000000000000001d1a16120c00000000000000201e1a16110a00000000000023201d19150f05000000000025231f1c18140c00000000002624221e1b17110900000000282623211d19140e000000002a282422201c1711090000002b292723211d19140e0000002c2a2824221f1b17110600002d2b292623211d18130b00002e2c2a2724221f1b160f03002f2d2b282523201c17120a00302e2c292623211d1a140d00302e2c292724221e1b161006312f2d2a282523201c17120b32302e2b292624211d19140e32302f2c2a2725211e1b161033312e2c2a2724221f1c171a33302f2d2a2825221f1b181e33312f2c2a2826231f1c192133302e2d2a282522201d1c2332302f2c2a272623201d202731302e2c2a282522201d242831302d2b29272423201d2627302f2c2b292623221f1e26282f2e2c29282524211e21272b2e2c2a28272422201e2428292d2b2927252321201f2628292b292826242120201f26272729282524212120201f2425252725242120201f1f1e2323232423211f1f1e1e1d1d20212122201e1d1d1d1c1c1b1e1f1f1e1c1c1c1b1b1b1a1a1c1c1d1b1b1a1a1919191918191a1a1817171716161616151516171414141313131312121212130f0f0e0e0e0e0e0e0d0d0d0e0707070707060606060606060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000700000000000000000000000a00000000000000000000000b00000000000000000000000d00000000000000000000000e0500000000000000000000100800000000000000000000110a00000000000000000000110c00000000000000000000120c00000000000000000000130d00000000000000000000130e02000000000000000000140e0500000000000000000015100700000000000000000015100800000000000000000016100800000000000000000016100900000000000000000016110a00000000000000000016110b00000000000000000016120c00000000000000000017120c00000000000000000017130d03000000000000000016130d05000000000000000016120d07000000000000000015120e07000000000000000015110d08000000000000000015110d08000000000000000014110c08000000000000000013100c070000000000000000110e0b070000000000000000100d0a0600000000000000000d0b070300000000000000000b07030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000807070707070706060605050f0e0d0c0c0a0a0909090808131311100f0e0d0b0b0a0a091717151412110f0e0c0a09081b191816151311100d0c0a071d1c1a18161413110e0c09071e1d1b19181614120f0d0a05201e1d1a19171413100c0a0321201e1b1a181512100d080022211f1c1a1816130f0c06002321201d1b181513100b01002422201e1b1916120f0900002523201e1b1815120e0600002523211e1c1915120c0000002523201e1b1814100b0000002623211e1b18130f080000002523201e1b17130e000000002623211d1a16120b000000002523201d19151108000000002622201d19140f010000000025221f1c18140c000000000024221e1b171109000000000023211d19150f02000000000022201c18140c000000000000211f1b171109000000000000201d1a150f000000000000001f1c18140c000000000000001e1b171108000000000000001c19150f00000000000000001b18120c00000000000000001a151106000000000000000018140d000000000000000000171109000000000000000000140e000000000000000000001109000000000000000000000e00000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808080808080808080808081212121211111111111111111818171717171716161717181d1d1c1c1c1b1b1b1b1c1d1c222121212020201f1f2021202524242423232323232424242827272726262625272727282b2a2a29292928292a2a2a2b2c2c2b2b2b2a2a2c2c2d2e2d2f2e2e2e2d2d2d2e2f2f30303130302f2f2f2f313132323334323131303031333334343536343332323133353636373738353433333235363838393939383535343437383a3a3b3b3a3936353434383b3b3c3c3d3b3a37363535393b3d3d3e3e3c3b383635353a3d3e3f3f3f3d3c393835353a3e3f4041413f3c3a3836343a3f404142433f3d3b3937343a41424243433f3d3b3a37343741434444453f3e3c393835323d434546463f3d3c3a3736333a404546473f3d3b3a383533393e4548493e3d3b39383533303e4345483e3c3b39373533313d4245463e3d3a3837353330394044463d3b3a3836343230323f43443c3b3937353432302d3c42433c3a38363533312f2c393f413b3937363432302e2b363b3f3a38373533312f2d2b34393c3837363432302e2c2a2f373a37363433312f2d2b2926333735353331302e2c2a27242e33353332302f2d2b2826222a2e3332312f2d2b29272320222a31312f2d2b292724211d1a242f2e2c2a282624211f1b171d2c2a28262523211e1b1814122826252322201d1b1815110b242422201e1d1b1816120d052b2a29272624201e1b171109312f2d2c2a292523201a10103433312f2c2b2823201515143a3534312e2d28251a1a19183e3c3836312d291f1f1e1d1c413e3d3a342d23222221201e423f3e3c362c29262625242242403f3c33312d292827262442413e3a3734322f2c2b2a2843413d3c393835322e2d2c2a4441403e3c3a383531302e2c444341403e3b3a373532302e474544413f3e3b393734323048464543413f3d3c38353330494846454341403d393735324b4948464444413e383735334c4a4a484644413e3a3937354d4c4a484644423f3a3938364d4b49484644413e3b3a39384d4c4a484744423f3c3b3a3a4d4c4a484745423f3d3c3b3c4d4c4a484645423f3e3d3b3e4d4b4a484644413e3d3c3d3e4d4b49474644423f3e3d3e404c4a49474543413e3d3c40404c4a48464543413f3e3d40424a4a48464442403e3d3c40424a4a484644423f3d3c3b41424a4948464442403d3c3a41424a4947464442403e3c3b4042494847464442403e3c3b4143494746444442403e3c3b40464947454442413f3d3c3b3c4b4745454342403f3d3b3a3a4e4645434241403e3c3b39414d45444341403e3d3b39384347444241403f3e3c3b394045404240403f3e3c3b3938424242413f3e3d3c3b3a383a4041423e3d3c3b393734333c414344383636353432302f3c4043442f2f2e2d2c2a2a2f383c3d41
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem unpackA021W005 : ∀ i : Fin 256,
    MassBound.row wordA021W005 i.val = (scoresA021W005[i.val]?).getD 0 := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I04 : 7615 ≤ phaseMass grid tA021W005 32 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 32 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I05 : 7615 ≤ phaseMass grid tA021W005 40 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 40 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I06 : 7615 ≤ phaseMass grid tA021W005 48 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 48 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I07 : 7615 ≤ phaseMass grid tA021W005 56 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 56 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I12 : 7615 ≤ phaseMass grid tA021W005 96 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 96 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I13 : 7615 ≤ phaseMass grid tA021W005 104 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 104 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I14 : 7615 ≤ phaseMass grid tA021W005 112 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 112 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I15 : 7615 ≤ phaseMass grid tA021W005 120 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 120 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I20 : 7615 ≤ phaseMass grid tA021W005 160 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 160 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I21 : 7615 ≤ phaseMass grid tA021W005 168 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 168 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I22 : 7615 ≤ phaseMass grid tA021W005 176 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 176 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I23 : 7615 ≤ phaseMass grid tA021W005 184 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 184 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I28 : 7615 ≤ phaseMass grid tA021W005 224 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 224 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I29 : 7615 ≤ phaseMass grid tA021W005 232 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 232 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I30 : 7615 ≤ phaseMass grid tA021W005 240 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 240 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I31 : 7615 ≤ phaseMass grid tA021W005 248 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 248 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I00 : 7615 ≤ phaseMass grid tA021W005 0 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 0 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I01 : 7615 ≤ phaseMass grid tA021W005 8 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 8 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I02 : 7615 ≤ phaseMass grid tA021W005 16 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 16 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I03 : 7615 ≤ phaseMass grid tA021W005 24 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 24 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I08 : 7615 ≤ phaseMass grid tA021W005 64 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 64 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I09 : 7615 ≤ phaseMass grid tA021W005 72 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 72 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I10 : 7615 ≤ phaseMass grid tA021W005 80 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 80 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I11 : 7615 ≤ phaseMass grid tA021W005 88 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 88 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I16 : 7615 ≤ phaseMass grid tA021W005 128 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 128 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I17 : 7615 ≤ phaseMass grid tA021W005 136 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 136 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I18 : 7615 ≤ phaseMass grid tA021W005 144 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 144 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I19 : 7615 ≤ phaseMass grid tA021W005 152 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 152 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I24 : 7615 ≤ phaseMass grid tA021W005 192 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 192 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I25 : 7615 ≤ phaseMass grid tA021W005 200 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 200 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I26 : 7615 ≤ phaseMass grid tA021W005 208 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 208 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA021W005I27 : 7615 ≤ phaseMass grid tA021W005 216 8 := by
  exact MassBound.applyPacked grid scoresA021W005 wordA021W005 unpackA021W005 216 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B000T032 : Rows grid tA021W005 21 5 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA021W005I000 blockA021W005I016
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B032T064 : Rows grid tA021W005 21 5 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA021W005I032 blockA021W005I048
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B064T096 : Rows grid tA021W005 21 5 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA021W005I064 blockA021W005I080
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B096T128 : Rows grid tA021W005 21 5 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA021W005I096 blockA021W005I112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B128T160 : Rows grid tA021W005 21 5 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA021W005I128 blockA021W005I144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B160T192 : Rows grid tA021W005 21 5 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA021W005I160 blockA021W005I176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B192T224 : Rows grid tA021W005 21 5 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA021W005I192 blockA021W005I208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B224T256 : Rows grid tA021W005 21 5 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA021W005I224 blockA021W005I240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B000T064 : Rows grid tA021W005 21 5 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA021W005B000T032 rowsA021W005B032T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B064T128 : Rows grid tA021W005 21 5 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA021W005B064T096 rowsA021W005B096T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B128T192 : Rows grid tA021W005 21 5 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA021W005B128T160 rowsA021W005B160T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B192T256 : Rows grid tA021W005 21 5 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA021W005B192T224 rowsA021W005B224T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B000T128 : Rows grid tA021W005 21 5 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA021W005B000T064 rowsA021W005B064T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA021W005B128T256 : Rows grid tA021W005 21 5 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA021W005B128T192 rowsA021W005B192T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem rowsA021W005 : Rows grid tA021W005 21 5 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA021W005B000T128 rowsA021W005B128T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem allMassA021W005 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA021W005 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA021W005I00
  · exact massA021W005I01
  · exact massA021W005I02
  · exact massA021W005I03
  · exact massA021W005I04
  · exact massA021W005I05
  · exact massA021W005I06
  · exact massA021W005I07
  · exact massA021W005I08
  · exact massA021W005I09
  · exact massA021W005I10
  · exact massA021W005I11
  · exact massA021W005I12
  · exact massA021W005I13
  · exact massA021W005I14
  · exact massA021W005I15
  · exact massA021W005I16
  · exact massA021W005I17
  · exact massA021W005I18
  · exact massA021W005I19
  · exact massA021W005I20
  · exact massA021W005I21
  · exact massA021W005I22
  · exact massA021W005I23
  · exact massA021W005I24
  · exact massA021W005I25
  · exact massA021W005I26
  · exact massA021W005I27
  · exact massA021W005I28
  · exact massA021W005I29
  · exact massA021W005I30
  · exact massA021W005I31
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem leafA021W005 : Covered grid 7615 21 5 :=
  .leaf 21 5 (by decide) tA021W005 (by decide) (by decide) rowsA021W005
    32 8 (by decide) (by decide) allMassA021W005
end EHP.Certificates.SexticProjectedPhase.F675_750
end
