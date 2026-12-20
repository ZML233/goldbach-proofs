import Conjectures.Erdos.P114.M3881
section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I160Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I160 : Rows grid tA021W022 21 22 160 161 :=
  rows_single (checked_row grid tA021W022 21 22 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨43944000,88723600⟩,⟨-48134800,-13359200⟩,⟨-88723600,-44632800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I160Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I161Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,false,16384000⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I161 : Rows grid tA021W022 21 22 161 162 :=
  rows_single (checked_row grid tA021W022 21 22 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨42488800,87469200⟩,⟨-50037400,-14600000⟩,⟨-88123000,-43944000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I161Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I162Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,false,16384000⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I162 : Rows grid tA021W022 21 22 162 163 :=
  rows_single (checked_row grid tA021W022 21 22 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨40930400,86004800⟩,⟨-51909200,-15831200⟩,⟨-87469200,-43229600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I162Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I163Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I163 : Rows grid tA021W022 21 22 163 164 :=
  rows_single (checked_row grid tA021W022 21 22 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨39273600,84333200⟩,⟨-53750200,-17052800⟩,⟨-86763600,-42488800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I163Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I164Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,false,22937600⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,false,29491200⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I164 : Rows grid tA021W022 21 22 164 165 :=
  rows_single (checked_row grid tA021W022 21 22 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨37522400,82457200⟩,⟨-55559000,-18264000⟩,⟨-86004800,-41721600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I164Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I165Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I165 : Rows grid tA021W022 21 22 165 166 :=
  rows_single (checked_row grid tA021W022 21 22 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨35680000,80383800⟩,⟨-57334200,-19464800⟩,⟨-85194200,-40930400⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I165Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I166Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I166 : Rows grid tA021W022 21 22 166 167 :=
  rows_single (checked_row grid tA021W022 21 22 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨33752800,78115800⟩,⟨-59075800,-20653600⟩,⟨-84333200,-40114400⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I166Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I167Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I167 : Rows grid tA021W022 21 22 167 168 :=
  rows_single (checked_row grid tA021W022 21 22 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨31743200,75660200⟩,⟨-60781000,-21830400⟩,⟨-83420400,-39273600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I167Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I168Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I168 : Rows grid tA021W022 21 22 168 169 :=
  rows_single (checked_row grid tA021W022 21 22 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨29657600,73021200⟩,⟨-62448400,-22993600⟩,⟨-82457200,-38409600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I168Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I169Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I169 : Rows grid tA021W022 21 22 169 170 :=
  rows_single (checked_row grid tA021W022 21 22 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨27500800,70208600⟩,⟨-64079400,-24142400⟩,⟨-81445000,-37522400⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I169Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I170Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I170 : Rows grid tA021W022 21 22 170 171 :=
  rows_single (checked_row grid tA021W022 21 22 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨25277600,67225200⟩,⟨-65672600,-25277600⟩,⟨-80383800,-36612000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I170Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I171Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,1⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,1⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I171 : Rows grid tA021W022 21 22 171 172 :=
  rows_single (checked_row grid tA021W022 21 22 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨22993600,64079400⟩,⟨-67225200,-26396800⟩,⟨-79273600,-35680000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I171Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I172Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I172 : Rows grid tA021W022 21 22 172 173 :=
  rows_single (checked_row grid tA021W022 21 22 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨20653600,60781000⟩,⟨-68737200,-27500800⟩,⟨-78115800,-34727200⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I172Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I173Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I173 : Rows grid tA021W022 21 22 173 174 :=
  rows_single (checked_row grid tA021W022 21 22 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨18264000,57334200⟩,⟨-70208600,-28588000⟩,⟨-76910400,-33752800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I173Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I174Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I174 : Rows grid tA021W022 21 22 174 175 :=
  rows_single (checked_row grid tA021W022 21 22 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨15831200,53750200⟩,⟨-71636600,-29657600⟩,⟨-75660200,-32757600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I174Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I175Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I175 : Rows grid tA021W022 21 22 175 176 :=
  rows_single (checked_row grid tA021W022 21 22 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨13359200,50037400⟩,⟨-73021200,-30709600⟩,⟨-74363800,-31743200⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I175Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B160T162 : Rows grid tA021W022 21 22 160 162 :=
  rows_join (l:=160) (m:=161) (u:=162) rA021W022I160 rA021W022I161
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B162T164 : Rows grid tA021W022 21 22 162 164 :=
  rows_join (l:=162) (m:=163) (u:=164) rA021W022I162 rA021W022I163
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B164T166 : Rows grid tA021W022 21 22 164 166 :=
  rows_join (l:=164) (m:=165) (u:=166) rA021W022I164 rA021W022I165
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B166T168 : Rows grid tA021W022 21 22 166 168 :=
  rows_join (l:=166) (m:=167) (u:=168) rA021W022I166 rA021W022I167
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B168T170 : Rows grid tA021W022 21 22 168 170 :=
  rows_join (l:=168) (m:=169) (u:=170) rA021W022I168 rA021W022I169
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B170T172 : Rows grid tA021W022 21 22 170 172 :=
  rows_join (l:=170) (m:=171) (u:=172) rA021W022I170 rA021W022I171
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B172T174 : Rows grid tA021W022 21 22 172 174 :=
  rows_join (l:=172) (m:=173) (u:=174) rA021W022I172 rA021W022I173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B174T176 : Rows grid tA021W022 21 22 174 176 :=
  rows_join (l:=174) (m:=175) (u:=176) rA021W022I174 rA021W022I175
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B160T164 : Rows grid tA021W022 21 22 160 164 :=
  rows_join (l:=160) (m:=162) (u:=164) blockA021W022I160B160T162 blockA021W022I160B162T164
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B164T168 : Rows grid tA021W022 21 22 164 168 :=
  rows_join (l:=164) (m:=166) (u:=168) blockA021W022I160B164T166 blockA021W022I160B166T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B168T172 : Rows grid tA021W022 21 22 168 172 :=
  rows_join (l:=168) (m:=170) (u:=172) blockA021W022I160B168T170 blockA021W022I160B170T172
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B172T176 : Rows grid tA021W022 21 22 172 176 :=
  rows_join (l:=172) (m:=174) (u:=176) blockA021W022I160B172T174 blockA021W022I160B174T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B160T168 : Rows grid tA021W022 21 22 160 168 :=
  rows_join (l:=160) (m:=164) (u:=168) blockA021W022I160B160T164 blockA021W022I160B164T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I160B168T176 : Rows grid tA021W022 21 22 168 176 :=
  rows_join (l:=168) (m:=172) (u:=176) blockA021W022I160B168T172 blockA021W022I160B172T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W022I160 : Rows grid tA021W022 21 22 160 176 :=
  rows_join (l:=160) (m:=168) (u:=176) blockA021W022I160B160T168 blockA021W022I160B168T176
end EHP.Certificates.SexticProjectedPhase.F200_350
end
section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I192 : Rows grid tA021W022 21 22 192 193 :=
  rows_single (checked_row grid tA021W022 21 22 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-50037400,-13359200⟩,⟨-89271000,-45294400⟩,⟨-46202800,-12111200⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I193 : Rows grid tA021W022 21 22 193 194 :=
  rows_single (checked_row grid tA021W022 21 22 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-53750200,-15831200⟩,⟨-89765200,-45928800⟩,⟨-44244200,-10856000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I194 : Rows grid tA021W022 21 22 194 195 :=
  rows_single (checked_row grid tA021W022 21 22 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-57334200,-18264000⟩,⟨-90203400,-46535200⟩,⟨-42257600,-9593600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I195 : Rows grid tA021W022 21 22 195 196 :=
  rows_single (checked_row grid tA021W022 21 22 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-60781000,-20653600⟩,⟨-90588400,-47113600⟩,⟨-40247200,-8325600⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I196 : Rows grid tA021W022 21 22 196 197 :=
  rows_single (checked_row grid tA021W022 21 22 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-64079400,-22993600⟩,⟨-90918800,-47664000⟩,⟨-38211600,-7052800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I197 : Rows grid tA021W022 21 22 197 198 :=
  rows_single (checked_row grid tA021W022 21 22 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-67225200,-25277600⟩,⟨-91194600,-48185600⟩,⟨-36152200,-5776000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I198 : Rows grid tA021W022 21 22 198 199 :=
  rows_single (checked_row grid tA021W022 21 22 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-70208600,-27500800⟩,⟨-91415800,-48677600⟩,⟨-34071800,-4495200⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I199 : Rows grid tA021W022 21 22 199 200 :=
  rows_single (checked_row grid tA021W022 21 22 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-73021200,-29657600⟩,⟨-91581000,-49140800⟩,⟨-31970400,-3212000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I200 : Rows grid tA021W022 21 22 200 201 :=
  rows_single (checked_row grid tA021W022 21 22 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-75660200,-31743200⟩,⟨-91691600,-49574400⟩,⟨-29850800,-1927200⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I201 : Rows grid tA021W022 21 22 201 202 :=
  rows_single (checked_row grid tA021W022 21 22 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-78115800,-33752800⟩,⟨-91747600,-49977600⟩,⟨-27713000,-640800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I202 : Rows grid tA021W022 21 22 202 203 :=
  rows_single (checked_row grid tA021W022 21 22 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-80383800,-35680000⟩,⟨-91750400,-50351200⟩,⟨-25558400,1129800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I203 : Rows grid tA021W022 21 22 203 204 :=
  rows_single (checked_row grid tA021W022 21 22 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-82457200,-37522400⟩,⟨-91750400,-50694400⟩,⟨-23387000,3381000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I204 : Rows grid tA021W022 21 22 204 205 :=
  rows_single (checked_row grid tA021W022 21 22 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-84333200,-39273600⟩,⟨-91750400,-51007200⟩,⟨-21203000,5629400⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I205 : Rows grid tA021W022 21 22 205 206 :=
  rows_single (checked_row grid tA021W022 21 22 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-86004800,-40930400⟩,⟨-91750400,-51289600⟩,⟨-19006400,7875000⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I206 : Rows grid tA021W022 21 22 206 207 :=
  rows_single (checked_row grid tA021W022 21 22 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-87469200,-42488800⟩,⟨-91750400,-51540000⟩,⟨-16797200,10116400⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W022I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W022I207 : Rows grid tA021W022 21 22 207 208 :=
  rows_single (checked_row grid tA021W022 21 22 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-88723600,-43944000⟩,⟨-91750400,-51760000⟩,⟨-14578200,12350800⟩,⟨0,0⟩⟩
    (by rfl) rA021W022I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B192T194 : Rows grid tA021W022 21 22 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA021W022I192 rA021W022I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B194T196 : Rows grid tA021W022 21 22 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA021W022I194 rA021W022I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B196T198 : Rows grid tA021W022 21 22 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA021W022I196 rA021W022I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B198T200 : Rows grid tA021W022 21 22 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA021W022I198 rA021W022I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B200T202 : Rows grid tA021W022 21 22 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA021W022I200 rA021W022I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B202T204 : Rows grid tA021W022 21 22 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA021W022I202 rA021W022I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B204T206 : Rows grid tA021W022 21 22 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA021W022I204 rA021W022I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B206T208 : Rows grid tA021W022 21 22 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA021W022I206 rA021W022I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B192T196 : Rows grid tA021W022 21 22 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA021W022I192B192T194 blockA021W022I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B196T200 : Rows grid tA021W022 21 22 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA021W022I192B196T198 blockA021W022I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B200T204 : Rows grid tA021W022 21 22 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA021W022I192B200T202 blockA021W022I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B204T208 : Rows grid tA021W022 21 22 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA021W022I192B204T206 blockA021W022I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B192T200 : Rows grid tA021W022 21 22 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA021W022I192B192T196 blockA021W022I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W022I192B200T208 : Rows grid tA021W022 21 22 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA021W022I192B200T204 blockA021W022I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W022I192 : Rows grid tA021W022 21 22 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA021W022I192B192T200 blockA021W022I192B200T208
end EHP.Certificates.SexticProjectedPhase.F200_350
end
