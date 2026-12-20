import Conjectures.Erdos.P114.M4025
import Conjectures.Erdos.P114.M3230
import Conjectures.Erdos.P114.M4093
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I224Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I224 : Rows grid tA000W043 0 43 224 225 :=
  rows_single (checked_row grid tA000W043 0 43 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-52428800,0⟩,⟨-50699200,0⟩,⟨0,37973600⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I224Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I225Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I225 : Rows grid tA000W043 0 43 225 226 :=
  rows_single (checked_row grid tA000W043 0 43 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-52368000,0⟩,⟨-50356000,0⟩,⟨0,38848800⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I225Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I226Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I226 : Rows grid tA000W043 0 43 226 227 :=
  rows_single (checked_row grid tA000W043 0 43 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-52178400,0⟩,⟨-49982400,0⟩,⟨0,39701600⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I226Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I227Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I227 : Rows grid tA000W043 0 43 227 228 :=
  rows_single (checked_row grid tA000W043 0 43 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-51863200,0⟩,⟨-49579200,0⟩,⟨0,40530400⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I227Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I228Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I228 : Rows grid tA000W043 0 43 228 229 :=
  rows_single (checked_row grid tA000W043 0 43 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-51423200,0⟩,⟨-49145600,0⟩,⟨0,41334400⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I228Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I229Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I229 : Rows grid tA000W043 0 43 229 230 :=
  rows_single (checked_row grid tA000W043 0 43 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-50859200,0⟩,⟨-48682400,0⟩,⟨0,42113600⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I229Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I230Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I230 : Rows grid tA000W043 0 43 230 231 :=
  rows_single (checked_row grid tA000W043 0 43 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-50173600,0⟩,⟨-48190400,0⟩,⟨0,42867200⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I230Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I231Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I231 : Rows grid tA000W043 0 43 231 232 :=
  rows_single (checked_row grid tA000W043 0 43 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-49366400,0⟩,⟨-47668800,0⟩,⟨0,43595200⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I231Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I232Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I232 : Rows grid tA000W043 0 43 232 233 :=
  rows_single (checked_row grid tA000W043 0 43 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-48440000,0⟩,⟨-47118400,0⟩,⟨0,44296800⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I232Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I233Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I233 : Rows grid tA000W043 0 43 233 234 :=
  rows_single (checked_row grid tA000W043 0 43 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-47396800,0⟩,⟨-46540000,0⟩,⟨0,44972000⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I233Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I234Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I234 : Rows grid tA000W043 0 43 234 235 :=
  rows_single (checked_row grid tA000W043 0 43 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-46240000,0⟩,⟨-45933600,0⟩,⟨0,45620000⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I234Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I235Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I235 : Rows grid tA000W043 0 43 235 236 :=
  rows_single (checked_row grid tA000W043 0 43 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-44972000,0⟩,⟨-45299200,0⟩,⟨0,46240000⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I235Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I236Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I236 : Rows grid tA000W043 0 43 236 237 :=
  rows_single (checked_row grid tA000W043 0 43 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-43595200,0⟩,⟨-44637600,0⟩,⟨0,46832800⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I236Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I237Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I237 : Rows grid tA000W043 0 43 237 238 :=
  rows_single (checked_row grid tA000W043 0 43 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-42113600,0⟩,⟨-43948800,0⟩,⟨0,47396800⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I237Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I238Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I238 : Rows grid tA000W043 0 43 238 239 :=
  rows_single (checked_row grid tA000W043 0 43 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-40530400,0⟩,⟨-43234400,0⟩,⟨0,47932800⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I238Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W043I239Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W043I239 : Rows grid tA000W043 0 43 239 240 :=
  rows_single (checked_row grid tA000W043 0 43 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-38848800,0⟩,⟨-42493600,0⟩,⟨0,48440000⟩,⟨0,0⟩⟩
    (by rfl) rA000W043I239Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B224T226 : Rows grid tA000W043 0 43 224 226 :=
  rows_join (l:=224) (m:=225) (u:=226) rA000W043I224 rA000W043I225
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B226T228 : Rows grid tA000W043 0 43 226 228 :=
  rows_join (l:=226) (m:=227) (u:=228) rA000W043I226 rA000W043I227
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B228T230 : Rows grid tA000W043 0 43 228 230 :=
  rows_join (l:=228) (m:=229) (u:=230) rA000W043I228 rA000W043I229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B230T232 : Rows grid tA000W043 0 43 230 232 :=
  rows_join (l:=230) (m:=231) (u:=232) rA000W043I230 rA000W043I231
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B232T234 : Rows grid tA000W043 0 43 232 234 :=
  rows_join (l:=232) (m:=233) (u:=234) rA000W043I232 rA000W043I233
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B234T236 : Rows grid tA000W043 0 43 234 236 :=
  rows_join (l:=234) (m:=235) (u:=236) rA000W043I234 rA000W043I235
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B236T238 : Rows grid tA000W043 0 43 236 238 :=
  rows_join (l:=236) (m:=237) (u:=238) rA000W043I236 rA000W043I237
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B238T240 : Rows grid tA000W043 0 43 238 240 :=
  rows_join (l:=238) (m:=239) (u:=240) rA000W043I238 rA000W043I239
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B224T228 : Rows grid tA000W043 0 43 224 228 :=
  rows_join (l:=224) (m:=226) (u:=228) blockA000W043I224B224T226 blockA000W043I224B226T228
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B228T232 : Rows grid tA000W043 0 43 228 232 :=
  rows_join (l:=228) (m:=230) (u:=232) blockA000W043I224B228T230 blockA000W043I224B230T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B232T236 : Rows grid tA000W043 0 43 232 236 :=
  rows_join (l:=232) (m:=234) (u:=236) blockA000W043I224B232T234 blockA000W043I224B234T236
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B236T240 : Rows grid tA000W043 0 43 236 240 :=
  rows_join (l:=236) (m:=238) (u:=240) blockA000W043I224B236T238 blockA000W043I224B238T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B224T232 : Rows grid tA000W043 0 43 224 232 :=
  rows_join (l:=224) (m:=228) (u:=232) blockA000W043I224B224T228 blockA000W043I224B228T232
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W043I224B232T240 : Rows grid tA000W043 0 43 232 240 :=
  rows_join (l:=232) (m:=236) (u:=240) blockA000W043I224B232T236 blockA000W043I224B236T240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W043I224 : Rows grid tA000W043 0 43 224 240 :=
  rows_join (l:=224) (m:=232) (u:=240) blockA000W043I224B224T232 blockA000W043I224B232T240
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
private def wordA000W043 : ℕ := 0x23211f1e1c1b1915110d000027262322201f1d19170e00002927262522211e1b181304002c2928272422201c19140b002c2b2a282623211e1b150f002e2d2b292725221f1c160f00302e2d2a292623201d17100031302d2b292724211d18100032302e2d2a2825221e1910003331302d2b2825221f1910003433302e2c2926231f1a12003533312f2c2a27241f1a13003634322f2d2a2724201b1400373432302d2b2824201b1400373533302e2b2825211c1400373533312f2b2925211c1400373533312e2c2926211c1400383634312f2d2925211d150038363432302c2a26221c1500393735322f2d2a26221c150038363432302d2a26211c140039373532302e2a26221d140039373533302d2a26221d14003a373533312d2a26221c140038363432302d2a26221b1400373534322f2d2926211b1400353333302e2c2925201b12003433312f2d2b2825201a12003432302d2b2927231f19120033312f2c292725221e19100033302f2c282523211d17100032302e2b2824211f1b160f00322f2d2b27231f1d19150e00312f2c2a27221d1b18130d00302e2c2927221b1916110c00302d2c292522191714100b002e2d2a2825221614110e09002d2b2a27252014110e0c08002c2a2827241e150e0c0a06002b282725201a140b090705002826211f1b18120705050300211d1c1a17141009020201001d1c1a1716130f0b000000001f1e1b191715110c000000002523221f1d17110b00000000262523211f1c190d0000000028272423201d1a16010000002a272623211e1b16050000002a292724221f1c17090000002c2a282623201c180f0200002d2b292624211d19120500002d2c2a2724211e19130700002f2d2a2825221f1a140a0000302d2b292623201b150b0000302e2c292724211c160d0000312f2c2a2725201d160e0000322f2d2b2825211d1810010032302e2b2925221e1911030033312e2c2926231f1911050033312f2d2927231e1a1306003432302c2a27231f1a13080034322f2d2a27241f1b1409003432302d2a2824201a140a003432302e2b2725211b150b003533302e2c2825211b150b003533312e2c2825211d160d003633312f2c2926211d160d003634312f2c2926221d170e003533312f2c2925221d170e0033312f2e2b2925221c170e0032312f2d2b2825211c170e00312f2d2b292724211c170e00302f2c2a272523211c160e002f2e2b282625211f1b150e002e2d2a272523211e1a150e002e2c292624211f1d19140e002d2a2825221f1d1b17130d002c292724211d1b1915110b002a292624201a1816130f0b00292725221f181514110e0900282523211d1412110e0c0800262522201d100f0d0b0906002523211d180c0b0908070500211e1b17130c07050503020018171512100b0101010101001a171513100d0600000000001f1d1814110d060000000000201f1d1a18150a000000000022211e1c1a161105000000002422201e1b17130a030000002623221f1c18140e06000000272523201e1a160f09000000292623221f1b17110b02000029272523201c19130c0400002a282624211e1a150e0500002b2a2725221f1a16100700002d2b282623201b17100800002e2c292724211c18120a00002f2c2a2725211e19120a0000302d2b2825221e1a140b0000302e2c2826231f1a150c0000302e2c292623201b150c0000312f2c2a27241f1b160d0000312f2d2b2724201c160d000032302e2a2824201c160e000033302d2b2825211d170f000032302e2b2825211d170f000033302e2c2826221d170f000033312f2c2926221d170e000032302e2b2825221c170e0000312f2d2a2824211d160e0000302e2c292724201c160e0000302e2b2926231f1b160e00002f2e2b2925221f1a160e00002f2d2b2825211e19140e00002e2c2a2725211d19130c00002d2c292724211c18130c00002c2b282623201c17110b00002c292825221f1b16110a00002b282724211e1a16100900002a282523201d19150e08000028272422201c18140d070000282524211f1b18130c060000262422201d1b17120a0400002423211e1c1916110802000022211f1c1a18141004000000211f1c1b1916130b000000001c1a191714120e09000000001a181615130f0d080000000021201e1c18151109040201002422211e1c1a160a07050200262422201e1a170d0b070400272523211e1c18120d09050028272522201d19140f0b06002a272623211d1914110d07002a292624211e1a15130d07002b2a2725221f1b17130e07002d2a2826231f1c19150f07002d2b282724201d1a151007002e2c292724211e1b171007002f2c2a2724211f1c171007002f2d2b282523201c17100600302e2b292724211d17100600312f2d2a2825211d18100500312f2d2b2825211d1810050032302e2c2925211d1810040034302e2c2925211d1810030033312f2b2925221d1810020033312e2b2925221d1810010032302e2b2824221c1710000032302d2b2825211c170f0000322f2d2a2724211c170f0000312f2d2a2724201c160d0000312e2c2a27231f1b160d0000312f2c2926231f1b150d0000302e2b2925231e1a140b00002f2d2b2826221e1a130b00002f2c2a2725221d19130900002e2c292724211c17120900002d2b282623201c17110800002c2a2825221f1b16100600002c292724211e1a150e0500002a292623201d19140d030000292825221f1c18130b010000282624221f1b171108000000272523201e1a160f050000002623221f1c191509020000002422201e1b1914030000000022211e1c1a150b00000000001f1b1916130f0a00000000001b191715120e0800000000001a181614110d030101010100221e1c18130f0705050302002725211d18100b0908060400282724221c100f0d0b0806002a2726231f1412110e0b07002b29272421171513100d09002c2b282521191816130f0b002e2b2826221d1b1915110b002f2c2a27231f1d1b17130c002f2e2b2825211f1d19140e00302f2c292623211f1a150e00322f2d2b272523201c17100033302d2b292725211d17100033312e2d2b2925231e1911003432302e2d292723201912003533312f2d2b2924201a1200373533312f2c2925201b1300383634322f2d2926211b1300393735332f2d2a26211c130039373532302c2a26211c130039363432302d2925211c1300383634312f2c2925211b1300383634312e2c2824201a1300373533312f2b2925201b1100373533302e2b2824201a1100363432302e2b28241f1912003634322f2d2b2724201a1100353332302c2a27231f1911003533312f2c2926221e1910003432312e2c2826221e180f0033312f2e2b2825221d170d0033312e2d2a2724211c170a0032302e2b292623201b150800302f2d2a2825221f1a1404002f2d2c2a2724211e1a1302002f2c2a292623201d191200002d2c292725221f1c181000002c2a282623211e1b170400002a28262422201c1a1501000028262523201f1b190e000000262423211f1d17110a000000201f1e1b191713100a0000001e1d1b191715120e07000000211f1d1c1917120d02020100292726211e1a160f060503002b292726241e180f090705002d2a292724221a0f0d0a06002d2c2a2826221d12100c08002f2d2b2926241f14120f0a00302e2c2a27241f1715110b00312e2d2a28241f1917130d0031302d2c2925201b19150e0033312e2c2926211d1a170f003431302d2a26221f1c1810003432302e2b2723211d1912003532312e2b2825221f1b12003534322f2c292723201b1400363532302d2b2825221c1400363433312e2c2926221d1400373534322f2d2a28231d160038363432302e2c28241d16003a383634322f2c28241f16003b383634322e2c28241f16003a383634322f2c28231f160039373533312e2b27231e16003a383633312e2b27231e160039373533302e2a28231e160038363432302d2b27231e160037363432302c2a27231d1600383533312f2c2926211d1400373533302e2b2925211b14003634322f2d2a2724201b14003634312f2c292623201a13003533312e2c2a26221e1912003432302d2c2926221c17110033322f2d2b2825211c16100032302f2c2a2824201b140f00322f2e2b292724201a130e00302f2c2b2826231f1a100c002f2d2c292725221f1a0e0a002e2c2a282624211e190c09002c2b29272523201e170a07002a2928252322201b1407040028272523221e1b17110b0200201e1d1c1a181613100a0000
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem unpackA000W043 : ∀ i : Fin 256,
    MassBound.row wordA000W043 i.val = (scoresA000W043[i.val]?).getD 0 := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I04 : 7615 ≤ phaseMass grid tA000W043 32 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 32 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I05 : 7615 ≤ phaseMass grid tA000W043 40 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 40 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I06 : 7615 ≤ phaseMass grid tA000W043 48 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 48 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I07 : 7615 ≤ phaseMass grid tA000W043 56 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 56 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I12 : 7615 ≤ phaseMass grid tA000W043 96 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 96 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I13 : 7615 ≤ phaseMass grid tA000W043 104 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 104 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I14 : 7615 ≤ phaseMass grid tA000W043 112 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 112 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I15 : 7615 ≤ phaseMass grid tA000W043 120 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 120 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I20 : 7615 ≤ phaseMass grid tA000W043 160 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 160 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I21 : 7615 ≤ phaseMass grid tA000W043 168 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 168 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I22 : 7615 ≤ phaseMass grid tA000W043 176 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 176 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I23 : 7615 ≤ phaseMass grid tA000W043 184 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 184 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I28 : 7615 ≤ phaseMass grid tA000W043 224 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 224 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I29 : 7615 ≤ phaseMass grid tA000W043 232 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 232 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I30 : 7615 ≤ phaseMass grid tA000W043 240 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 240 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I31 : 7615 ≤ phaseMass grid tA000W043 248 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 248 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I00 : 7615 ≤ phaseMass grid tA000W043 0 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 0 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I01 : 7615 ≤ phaseMass grid tA000W043 8 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 8 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I02 : 7615 ≤ phaseMass grid tA000W043 16 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 16 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I03 : 7615 ≤ phaseMass grid tA000W043 24 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 24 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I08 : 7615 ≤ phaseMass grid tA000W043 64 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 64 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I09 : 7615 ≤ phaseMass grid tA000W043 72 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 72 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I10 : 7615 ≤ phaseMass grid tA000W043 80 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 80 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I11 : 7615 ≤ phaseMass grid tA000W043 88 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 88 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I16 : 7615 ≤ phaseMass grid tA000W043 128 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 128 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I17 : 7615 ≤ phaseMass grid tA000W043 136 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 136 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I18 : 7615 ≤ phaseMass grid tA000W043 144 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 144 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I19 : 7615 ≤ phaseMass grid tA000W043 152 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 152 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I24 : 7615 ≤ phaseMass grid tA000W043 192 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 192 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I25 : 7615 ≤ phaseMass grid tA000W043 200 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 200 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I26 : 7615 ≤ phaseMass grid tA000W043 208 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 208 rfl rfl rfl (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem massA000W043I27 : 7615 ≤ phaseMass grid tA000W043 216 8 := by
  exact MassBound.applyPacked grid scoresA000W043 wordA000W043 unpackA000W043 216 rfl rfl rfl (by decide) (by decide +kernel)
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B000T032 : Rows grid tA000W043 0 43 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA000W043I000 blockA000W043I016
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B032T064 : Rows grid tA000W043 0 43 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA000W043I032 blockA000W043I048
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B064T096 : Rows grid tA000W043 0 43 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA000W043I064 blockA000W043I080
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B096T128 : Rows grid tA000W043 0 43 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA000W043I096 blockA000W043I112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B128T160 : Rows grid tA000W043 0 43 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA000W043I128 blockA000W043I144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B160T192 : Rows grid tA000W043 0 43 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA000W043I160 blockA000W043I176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B192T224 : Rows grid tA000W043 0 43 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA000W043I192 blockA000W043I208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B224T256 : Rows grid tA000W043 0 43 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA000W043I224 blockA000W043I240
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B000T064 : Rows grid tA000W043 0 43 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA000W043B000T032 rowsA000W043B032T064
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B064T128 : Rows grid tA000W043 0 43 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA000W043B064T096 rowsA000W043B096T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B128T192 : Rows grid tA000W043 0 43 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA000W043B128T160 rowsA000W043B160T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B192T256 : Rows grid tA000W043 0 43 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA000W043B192T224 rowsA000W043B224T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B000T128 : Rows grid tA000W043 0 43 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA000W043B000T064 rowsA000W043B064T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rowsA000W043B128T256 : Rows grid tA000W043 0 43 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA000W043B128T192 rowsA000W043B192T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem rowsA000W043 : Rows grid tA000W043 0 43 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA000W043B000T128 rowsA000W043B128T256
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem allMassA000W043 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA000W043 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA000W043I00
  · exact massA000W043I01
  · exact massA000W043I02
  · exact massA000W043I03
  · exact massA000W043I04
  · exact massA000W043I05
  · exact massA000W043I06
  · exact massA000W043I07
  · exact massA000W043I08
  · exact massA000W043I09
  · exact massA000W043I10
  · exact massA000W043I11
  · exact massA000W043I12
  · exact massA000W043I13
  · exact massA000W043I14
  · exact massA000W043I15
  · exact massA000W043I16
  · exact massA000W043I17
  · exact massA000W043I18
  · exact massA000W043I19
  · exact massA000W043I20
  · exact massA000W043I21
  · exact massA000W043I22
  · exact massA000W043I23
  · exact massA000W043I24
  · exact massA000W043I25
  · exact massA000W043I26
  · exact massA000W043I27
  · exact massA000W043I28
  · exact massA000W043I29
  · exact massA000W043I30
  · exact massA000W043I31
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem leafA000W043 : Covered grid 7615 0 43 :=
  .leaf 0 43 (by decide) tA000W043 (by decide) (by decide) rowsA000W043
    32 8 (by decide) (by decide) allMassA000W043
end EHP.Certificates.SexticProjectedPhase.F000_200
end
section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem cover : Covered grid 7615 0 43 := leafA000W043
end EHP.Certificates.SexticProjectedPhase.F000_200
end
