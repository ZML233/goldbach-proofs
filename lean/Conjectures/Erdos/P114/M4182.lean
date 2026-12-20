import Conjectures.Erdos.P114.M3997
import Conjectures.Erdos.P114.M3251
import Conjectures.Erdos.P114.M4137
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨9,20⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨5,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,25⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I192 : Rows grid tA026W006 26 6 192 193 :=
  rows_single (checked_row grid tA026W006 26 6 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-84069000,-55495800⟩,⟨-188151000,-163468800⟩,⟨-75246000,-51356700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨11,19⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨6,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I193 : Rows grid tA026W006 26 6 193 194 :=
  rows_single (checked_row grid tA026W006 26 6 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-92688000,-63674100⟩,⟨-189495000,-165080700⟩,⟨-70767000,-47185200⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨8,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨4,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I194 : Rows grid tA026W006 26 6 194 195 :=
  rows_single (checked_row grid tA026W006 26 6 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-101085000,-71695800⟩,⟨-190722000,-166595400⟩,⟨-66243000,-42984000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨6,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I195 : Rows grid tA026W006 26 6 195 196 :=
  rows_single (checked_row grid tA026W006 26 6 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-109236000,-79547400⟩,⟨-191838000,-168007500⟩,⟨-61680000,-38761200⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨7,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨1,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I196 : Rows grid tA026W006 26 6 196 197 :=
  rows_single (checked_row grid tA026W006 26 6 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-117126000,-87207300⟩,⟨-192837000,-169319700⟩,⟨-57081000,-34511400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨9,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨5,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,false,19660800⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I197 : Rows grid tA026W006 26 6 197 198 :=
  rows_single (checked_row grid tA026W006 26 6 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-124734000,-94656600⟩,⟨-193722000,-170529300⟩,⟨-52446000,-30242700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨7,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨4,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I198 : Rows grid tA026W006 26 6 198 199 :=
  rows_single (checked_row grid tA026W006 26 6 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-132042000,-101879100⟩,⟨-194487000,-171633600⟩,⟨-47778000,-25955100⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨9,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,10⟩,false,0⟩,⟨⟨10,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I199 : Rows grid tA026W006 26 6 199 200 :=
  rows_single (checked_row grid tA026W006 26 6 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-139029000,-108853200⟩,⟨-195138000,-172638000⟩,⟨-43086000,-21651300⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨7,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,10⟩,false,0⟩,⟨⟨10,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,9⟩,false,0⟩,⟨⟨9,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I200 : Rows grid tA026W006 26 6 200 201 :=
  rows_single (checked_row grid tA026W006 26 6 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-145683000,-115568100⟩,⟨-195669000,-173537100⟩,⟨-38364000,-17334000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,9⟩,false,0⟩,⟨⟨9,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I201 : Rows grid tA026W006 26 6 201 202 :=
  rows_single (checked_row grid tA026W006 26 6 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-151989000,-122002200⟩,⟨-196083000,-174333600⟩,⟨-33621000,-13008600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨5,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I202 : Rows grid tA026W006 26 6 202 203 :=
  rows_single (checked_row grid tA026W006 26 6 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-157926000,-128144700⟩,⟨-196380000,-175022100⟩,⟨-28857000,-8672400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I203 : Rows grid tA026W006 26 6 203 204 :=
  rows_single (checked_row grid tA026W006 26 6 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-163482000,-133976700⟩,⟨-196557000,-175608000⟩,⟨-24075000,-4333500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I204 : Rows grid tA026W006 26 6 204 205 :=
  rows_single (checked_row grid tA026W006 26 6 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-168645000,-139487400⟩,⟨-196608000,-176085900⟩,⟨-19278000,9000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I205 : Rows grid tA026W006 26 6 205 206 :=
  rows_single (checked_row grid tA026W006 26 6 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-173400000,-144660600⟩,⟨-196608000,-176458500⟩,⟨-14472000,4833000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I206 : Rows grid tA026W006 26 6 206 207 :=
  rows_single (checked_row grid tA026W006 26 6 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-177738000,-149485500⟩,⟨-196608000,-176725800⟩,⟨-9654000,9654000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I207 : Rows grid tA026W006 26 6 207 208 :=
  rows_single (checked_row grid tA026W006 26 6 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-181650000,-153951300⟩,⟨-196608000,-176458500⟩,⟨-4833000,14472000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B192T194 : Rows grid tA026W006 26 6 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA026W006I192 rA026W006I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B194T196 : Rows grid tA026W006 26 6 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA026W006I194 rA026W006I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B196T198 : Rows grid tA026W006 26 6 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA026W006I196 rA026W006I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B198T200 : Rows grid tA026W006 26 6 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA026W006I198 rA026W006I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B200T202 : Rows grid tA026W006 26 6 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA026W006I200 rA026W006I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B202T204 : Rows grid tA026W006 26 6 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA026W006I202 rA026W006I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B204T206 : Rows grid tA026W006 26 6 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA026W006I204 rA026W006I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B206T208 : Rows grid tA026W006 26 6 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA026W006I206 rA026W006I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B192T196 : Rows grid tA026W006 26 6 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA026W006I192B192T194 blockA026W006I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B196T200 : Rows grid tA026W006 26 6 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA026W006I192B196T198 blockA026W006I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B200T204 : Rows grid tA026W006 26 6 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA026W006I192B200T202 blockA026W006I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B204T208 : Rows grid tA026W006 26 6 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA026W006I192B204T206 blockA026W006I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B192T200 : Rows grid tA026W006 26 6 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA026W006I192B192T196 blockA026W006I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I192B200T208 : Rows grid tA026W006 26 6 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA026W006I192B200T204 blockA026W006I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA026W006I192 : Rows grid tA026W006 26 6 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA026W006I192B192T200 blockA026W006I192B200T208
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I224Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I224 : Rows grid tA026W006 26 6 224 225 :=
  rows_single (checked_row grid tA026W006 26 6 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-186693000,-159948000⟩,⟨-181650000,-156043800⟩,⟨67705200,92688000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I224Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I225Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I225 : Rows grid tA026W006 26 6 225 226 :=
  rows_single (checked_row grid tA026W006 26 6 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-183441000,-156043800⟩,⟨-179748000,-153951300⟩,⟨71695800,96915000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I225Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I226Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I226 : Rows grid tA026W006 26 6 226 227 :=
  rows_single (checked_row grid tA026W006 26 6 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-179748000,-151764300⟩,⟨-177738000,-151764300⟩,⟨75645900,101085000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I226Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I227Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I227 : Rows grid tA026W006 26 6 227 228 :=
  rows_single (checked_row grid tA026W006 26 6 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-175623000,-147117600⟩,⟨-175623000,-149485500⟩,⟨79547400,105192000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I227Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I228Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I228 : Rows grid tA026W006 26 6 228 229 :=
  rows_single (checked_row grid tA026W006 26 6 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-171075000,-142117200⟩,⟨-173400000,-147117600⟩,⟨83403000,109236000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I228Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I229Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I229 : Rows grid tA026W006 26 6 229 230 :=
  rows_single (checked_row grid tA026W006 26 6 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-166113000,-136773900⟩,⟨-171075000,-144660600⟩,⟨87207300,113217000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I229Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I230Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I230 : Rows grid tA026W006 26 6 230 231 :=
  rows_single (checked_row grid tA026W006 26 6 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-160752000,-131098500⟩,⟨-168645000,-142117200⟩,⟨90960300,117126000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I230Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I231Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I231 : Rows grid tA026W006 26 6 231 232 :=
  rows_single (checked_row grid tA026W006 26 6 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-155004000,-125109900⟩,⟨-166113000,-139487400⟩,⟨94656600,120966000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I231Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I232Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I232 : Rows grid tA026W006 26 6 232 233 :=
  rows_single (checked_row grid tA026W006 26 6 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-148881000,-118821600⟩,⟨-163482000,-136773900⟩,⟨98296200,124734000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I232Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I233Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I233 : Rows grid tA026W006 26 6 233 234 :=
  rows_single (checked_row grid tA026W006 26 6 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-142401000,-112244400⟩,⟨-160752000,-133976700⟩,⟨101879100,128427000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I233Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I234Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I234 : Rows grid tA026W006 26 6 234 235 :=
  rows_single (checked_row grid tA026W006 26 6 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-135576000,-105397200⟩,⟨-157926000,-131098500⟩,⟨105397200,132042000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I234Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I235Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I235 : Rows grid tA026W006 26 6 235 236 :=
  rows_single (checked_row grid tA026W006 26 6 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-128427000,-98296200⟩,⟨-155004000,-128144700⟩,⟨108853200,135576000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I235Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I236Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I236 : Rows grid tA026W006 26 6 236 237 :=
  rows_single (checked_row grid tA026W006 26 6 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-120966000,-90960300⟩,⟨-151989000,-125109900⟩,⟨112244400,139029000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I236Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I237Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,37⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,38⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I237 : Rows grid tA026W006 26 6 237 238 :=
  rows_single (checked_row grid tA026W006 26 6 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-113217000,-83403000⟩,⟨-148881000,-122002200⟩,⟨115568100,142401000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I237Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I238Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,3276800⟩],[⟨⟨0,38⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I238 : Rows grid tA026W006 26 6 238 239 :=
  rows_single (checked_row grid tA026W006 26 6 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-105192000,-75645900⟩,⟨-145683000,-118821600⟩,⟨118821600,145683000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I238Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I239Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,37⟩,false,3276800⟩],[⟨⟨0,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,6553600⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,48⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I239 : Rows grid tA026W006 26 6 239 240 :=
  rows_single (checked_row grid tA026W006 26 6 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-96915000,-67705200⟩,⟨-142401000,-115568100⟩,⟨122002200,148881000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I239Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B224T226 : Rows grid tA026W006 26 6 224 226 :=
  rows_join (l:=224) (m:=225) (u:=226) rA026W006I224 rA026W006I225
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B226T228 : Rows grid tA026W006 26 6 226 228 :=
  rows_join (l:=226) (m:=227) (u:=228) rA026W006I226 rA026W006I227
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B228T230 : Rows grid tA026W006 26 6 228 230 :=
  rows_join (l:=228) (m:=229) (u:=230) rA026W006I228 rA026W006I229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B230T232 : Rows grid tA026W006 26 6 230 232 :=
  rows_join (l:=230) (m:=231) (u:=232) rA026W006I230 rA026W006I231
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B232T234 : Rows grid tA026W006 26 6 232 234 :=
  rows_join (l:=232) (m:=233) (u:=234) rA026W006I232 rA026W006I233
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B234T236 : Rows grid tA026W006 26 6 234 236 :=
  rows_join (l:=234) (m:=235) (u:=236) rA026W006I234 rA026W006I235
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B236T238 : Rows grid tA026W006 26 6 236 238 :=
  rows_join (l:=236) (m:=237) (u:=238) rA026W006I236 rA026W006I237
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B238T240 : Rows grid tA026W006 26 6 238 240 :=
  rows_join (l:=238) (m:=239) (u:=240) rA026W006I238 rA026W006I239
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B224T228 : Rows grid tA026W006 26 6 224 228 :=
  rows_join (l:=224) (m:=226) (u:=228) blockA026W006I224B224T226 blockA026W006I224B226T228
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B228T232 : Rows grid tA026W006 26 6 228 232 :=
  rows_join (l:=228) (m:=230) (u:=232) blockA026W006I224B228T230 blockA026W006I224B230T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B232T236 : Rows grid tA026W006 26 6 232 236 :=
  rows_join (l:=232) (m:=234) (u:=236) blockA026W006I224B232T234 blockA026W006I224B234T236
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B236T240 : Rows grid tA026W006 26 6 236 240 :=
  rows_join (l:=236) (m:=238) (u:=240) blockA026W006I224B236T238 blockA026W006I224B238T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B224T232 : Rows grid tA026W006 26 6 224 232 :=
  rows_join (l:=224) (m:=228) (u:=232) blockA026W006I224B224T228 blockA026W006I224B228T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I224B232T240 : Rows grid tA026W006 26 6 232 240 :=
  rows_join (l:=232) (m:=236) (u:=240) blockA026W006I224B232T236 blockA026W006I224B236T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA026W006I224 : Rows grid tA026W006 26 6 224 240 :=
  rows_join (l:=224) (m:=232) (u:=240) blockA026W006I224B224T232 blockA026W006I224B232T240
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
private def wordA026W006 : ℕ := 0x31302e2e2d2c2a2934393d3d36353333312f2d2c393d4041383636353332312f3d4044453a38373635333235404446493c3a3938363533384246484b3d3c3a3a3836353c43474a4d3f3d3c3a3938363d44484b4e3f3f3d3b3a39373e45484d51413f3f3d3b39373d454a4f5141413f3d3c3a3838424b51554241403e3c3a3936464e53544342403e3d3b3936494f52534442413f3d3b39384a5152524443413f3d3b3a3e4a4f5051454341403e3b3a424a4e4f50454341403d3b3b444a4b4d4e4543423f3d3d3c46494a4b4c4544423f3d3d3c4748494a4a4544413f3e3d3f46474849494543413e3e3d4145474848494543413f3e3d4345464747484543413e3d3d4244464647474442413e3e3d4043444545454441403e3e3d3e424343434543413f3d3d3c3b404141434342403e3c3c3b3a3e3f404141403f3d3b3a3a393c3d3e3f3f3f3e3a3a3939383b3c3c3d3d3e3b3939383837383a3a3b3b3c3a383737363636383838393a3836363535343435363637393634333332323233343434363333323131313030313231333130302f2e2e2e2d2f2e2f2f2e2e2d2d2c2b2b2b2b2c2c2c2b2b2a2a292928282929292828282727262625252525262424232323222221212222221f1f1f1f1e1e1e1d1d1e1d1e1a1a1a1a191919191819191a1514141414141413131313140c0c0c0c0b0b0b0b0b0b0b0c0900000000000000000000000e0800000000000000000000120e0700000000000000000016120d0500000000000000001a17120d00000000000000001d1a16110a00000000000000201d1915100600000000000022201c18140d00000000000024211f1b17110700000000002623201d19140d00000000002725221f1b17110700000000282624201d18140d00000000292725221f1b1710060000002a282624201c18130b0000002b292725211f1a160f0000002c2a282522201c17120a00002d2b292623211e1a140d00002e2c2a2724211f1b161007002e2d2b282522201c17120b002f2d2b282623211d1a150e00302e2c292724221e1b161108302f2d2a2825221f1c17120b312f2c2a2725221f1c18130e302f2d2b282523201d19140f312f2c2a292623211d1a1619302e2c2a282523201d1a161c302e2c2a272523211e1b171f2f2e2c29282523201d1a19222e2d2b28272522201e1b1e232e2c2a292624221f1d1a20232d2b29272523211f1c1920222b2928262422201d1b1a23252a28272423201f1d1c20242528272423211f1d1d1c202223262423211f1e1d1d1c2021212322211e1d1c1c1c1b1e1f1f21201e1c1b1b1b1a1a1c1d1d1d1c1a1a1a191919181a1a1b1919191818181717171718191616161515151414141415151312121212111111111111120e0e0e0e0e0e0d0d0d0d0d0d0707060606060606060606060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000900000000000000000000000a00000000000000000000000c00000000000000000000000d00000000000000000000000e05000000000000000000000f0700000000000000000000100900000000000000000000110a00000000000000000000120c00000000000000000000120c00000000000000000000130d00000000000000000000130d01000000000000000000140e04000000000000000000140e05000000000000000000140f05000000000000000000140e06000000000000000000140f06000000000000000000150f07000000000000000000151008000000000000000000140f09000000000000000000140f09000000000000000000131009000000000000000000130f0a000000000000000000130f09000000000000000000130e09000000000000000000120e09000000000000000000110d09000000000000000000100c080000000000000000000e0b070000000000000000000d09050000000000000000000a06000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909090808080808070707070e0e0d0c0c0c0b0b0b0a0a0a131212100f0e0d0d0c0c0b0c181615141311100e0d0c0c0d1b1a1817151312100e0c0c0d1e1c1a1917151312100d0c08201d1c1a19171513110e0c09211f1e1c1a181614120f0c0822201f1d1b191614120f0c072322201e1c1a1715120f0b042522211f1c1b1815110f0a002523221f1d1a1815120e0700262422201e1b1814110d0400272522201d1a1815110b0000272523201e1b171410090000272522201d1a16130e040000282523201d1a16110c000000272522201d191510090000002824221f1c18140f040000002725221e1c17130d000000002624211e1b17120a000000002623201d1a1610030000000026221f1c19140d000000000025211e1b17120a000000000024201e1a160f000000000000231f1d19130d000000000000221e1b171108000000000000201d1a150e000000000000001f1b18130b000000000000001e1a161006000000000000001d19140d00000000000000001b171109000000000000000019140e000000000000000000171109000000000000000000140e000000000000000000001109000000000000000000000d00000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808080808080808080808081212121211111111111111121818171717171717161717181d1d1c1c1c1c1b1b1c1c1d1c2221212120202020202021212525242423232323232425252828272726262627272828282b2a2a2a292929292a2b2b2b2e2d2d2c2c2c2b2c2d2d2e2e2f2f2e2e2e2d2d2e2f3030313231313130302f31313332333433323232313233343535353734343333323435363737373937353534343538383839393a383636353537393a3a3b3b3b3937363535393b3c3c3d3d3d3a393737363a3d3d3e3f3f3e3b3a3737363b3e3f3f40413f3c3b3837373d40404141413f3d3c3937373d4042424343403e3b3a37363d4142434444403e3c3a38363c4244444545413e3c3b3836354144454646403f3c3a3936343f45464748403e3d3a3837343c43474849403e3c3b3836343940464a4a3f3e3c3a393634313f44484b3f3d3c3a383634323f4347483f3d3b39383633313c4346483e3c3b3937353330364244463d3c3a3836343330333d44453d3b3937363432302d3b41433b3a38373533312f2c393e413a3837363432302e2b363b3f3937363432312f2d2b32393c37353533312f2e2c292e353836353332302f2d2b28243135343332312f2d2b2926222c303331312f2e2b29262320262b31302e2c2a282623211d1c252d2c2a28272523211d1b171f2a2827252422201d1b18151726252423211f1d1b1816120c2d2c2a29272523211e1b170f32312f2e2b292724221e180f363532312f2d2a27251f15143c3a3533322f2c29241d1918403f3d3835302c28201d1c1a41403f3c39342d262121201e42413f3d3c362e25242322204342403e3b352e2c282726244442403e3b3533302d2a28264443403d3a383533302c2b284542403e3c3a3836322e2d2a444341403e3d3a3735312f2c47454442403e3c3a3733312e48474544423f3e3b393533304a48474543413f3d3b3635324a4948464342413f3c3735324b4a4947464442403d3937344d4c4a49484643413c3937354e4c4a49474543403d3938364e4c4b49474542403c3a39374e4c4a49474543403d3b39384e4c4a48474543403d3c3a3a4d4c4a484644423f3d3c3b3b4d4b49484644423f3d3c3a3c4c4b49474543413e3d3c3b3e4b4a48474543413f3d3b3a3e4a4948464442403e3c3b393e4a49484643413f3d3c3b393e4a48484644413f3c3b39383e4a48464644413f3d3b38373d4948464443413f3d3b39363b4947464442413f3d3a3937394847454442403f3d3a39373c4745454342403e3d3a3937354644434240403d3b3938363c44444241403e3d3b39383637434241403f3d3c3a393636384141403e3d3c3a3934313b3b403f3e3c3c3b373332363b3c3c3b3b38353432302e393d3d3635343331302f2c30383c3e2e2d2c2b2a2928272f35383b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem unpackA026W006 : ∀ i : Fin 256,
    MassBound.row wordA026W006 i.val = (scoresA026W006[i.val]?).getD 0 := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I04 : 7615 ≤ phaseMass grid tA026W006 32 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 32 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I05 : 7615 ≤ phaseMass grid tA026W006 40 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 40 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I06 : 7615 ≤ phaseMass grid tA026W006 48 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 48 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I07 : 7615 ≤ phaseMass grid tA026W006 56 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 56 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I12 : 7615 ≤ phaseMass grid tA026W006 96 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 96 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I13 : 7615 ≤ phaseMass grid tA026W006 104 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 104 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I14 : 7615 ≤ phaseMass grid tA026W006 112 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 112 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I15 : 7615 ≤ phaseMass grid tA026W006 120 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 120 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I20 : 7615 ≤ phaseMass grid tA026W006 160 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 160 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I21 : 7615 ≤ phaseMass grid tA026W006 168 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 168 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I22 : 7615 ≤ phaseMass grid tA026W006 176 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 176 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I23 : 7615 ≤ phaseMass grid tA026W006 184 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 184 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I28 : 7615 ≤ phaseMass grid tA026W006 224 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 224 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I29 : 7615 ≤ phaseMass grid tA026W006 232 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 232 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I30 : 7615 ≤ phaseMass grid tA026W006 240 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 240 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I31 : 7615 ≤ phaseMass grid tA026W006 248 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 248 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I00 : 7615 ≤ phaseMass grid tA026W006 0 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 0 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I01 : 7615 ≤ phaseMass grid tA026W006 8 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 8 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I02 : 7615 ≤ phaseMass grid tA026W006 16 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 16 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I03 : 7615 ≤ phaseMass grid tA026W006 24 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 24 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I08 : 7615 ≤ phaseMass grid tA026W006 64 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 64 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I09 : 7615 ≤ phaseMass grid tA026W006 72 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 72 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I10 : 7615 ≤ phaseMass grid tA026W006 80 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 80 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I11 : 7615 ≤ phaseMass grid tA026W006 88 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 88 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I16 : 7615 ≤ phaseMass grid tA026W006 128 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 128 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I17 : 7615 ≤ phaseMass grid tA026W006 136 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 136 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I18 : 7615 ≤ phaseMass grid tA026W006 144 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 144 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I19 : 7615 ≤ phaseMass grid tA026W006 152 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 152 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I24 : 7615 ≤ phaseMass grid tA026W006 192 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 192 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I25 : 7615 ≤ phaseMass grid tA026W006 200 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 200 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I26 : 7615 ≤ phaseMass grid tA026W006 208 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 208 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA026W006I27 : 7615 ≤ phaseMass grid tA026W006 216 8 := by
  exact MassBound.applyPacked grid scoresA026W006 wordA026W006 unpackA026W006 216 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B000T032 : Rows grid tA026W006 26 6 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA026W006I000 blockA026W006I016
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B032T064 : Rows grid tA026W006 26 6 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA026W006I032 blockA026W006I048
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B064T096 : Rows grid tA026W006 26 6 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA026W006I064 blockA026W006I080
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B096T128 : Rows grid tA026W006 26 6 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA026W006I096 blockA026W006I112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B128T160 : Rows grid tA026W006 26 6 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA026W006I128 blockA026W006I144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B160T192 : Rows grid tA026W006 26 6 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA026W006I160 blockA026W006I176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B192T224 : Rows grid tA026W006 26 6 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA026W006I192 blockA026W006I208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B224T256 : Rows grid tA026W006 26 6 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA026W006I224 blockA026W006I240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B000T064 : Rows grid tA026W006 26 6 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA026W006B000T032 rowsA026W006B032T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B064T128 : Rows grid tA026W006 26 6 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA026W006B064T096 rowsA026W006B096T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B128T192 : Rows grid tA026W006 26 6 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA026W006B128T160 rowsA026W006B160T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B192T256 : Rows grid tA026W006 26 6 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA026W006B192T224 rowsA026W006B224T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B000T128 : Rows grid tA026W006 26 6 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA026W006B000T064 rowsA026W006B064T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA026W006B128T256 : Rows grid tA026W006 26 6 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA026W006B128T192 rowsA026W006B192T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem rowsA026W006 : Rows grid tA026W006 26 6 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA026W006B000T128 rowsA026W006B128T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem allMassA026W006 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA026W006 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA026W006I00
  · exact massA026W006I01
  · exact massA026W006I02
  · exact massA026W006I03
  · exact massA026W006I04
  · exact massA026W006I05
  · exact massA026W006I06
  · exact massA026W006I07
  · exact massA026W006I08
  · exact massA026W006I09
  · exact massA026W006I10
  · exact massA026W006I11
  · exact massA026W006I12
  · exact massA026W006I13
  · exact massA026W006I14
  · exact massA026W006I15
  · exact massA026W006I16
  · exact massA026W006I17
  · exact massA026W006I18
  · exact massA026W006I19
  · exact massA026W006I20
  · exact massA026W006I21
  · exact massA026W006I22
  · exact massA026W006I23
  · exact massA026W006I24
  · exact massA026W006I25
  · exact massA026W006I26
  · exact massA026W006I27
  · exact massA026W006I28
  · exact massA026W006I29
  · exact massA026W006I30
  · exact massA026W006I31
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem leafA026W006 : Covered grid 7615 26 6 :=
  .leaf 26 6 (by decide) tA026W006 (by decide) (by decide) rowsA026W006
    32 8 (by decide) (by decide) allMassA026W006
end EHP.Certificates.SexticProjectedPhase.F675_750
end
