import Conjectures.Erdos.P114.M3884
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I176Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I176 : Rows grid tA000W010 0 10 176 177 :=
  rows_single (checked_row grid tA000W010 0 10 176 ⟨1310720000,⟨501520000,589360000⟩,⟨1170700000,1211000000⟩,⟨52826200,88051700⟩,⟨-116179300,-79826600⟩,⟨-61379500,-33016200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I176Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I177Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I177 : Rows grid tA000W010 0 10 177 178 :=
  rows_single (checked_row grid tA000W010 0 10 177 ⟨1310720000,⟨589240000,673900000⟩,⟨1124180000,1170820000⟩,⟨49081200,83626600⟩,⟨-117245200,-80911600⟩,⟨-58702400,-30905000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I177Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I178Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I178 : Rows grid tA000W010 0 10 178 179 :=
  rows_single (checked_row grid tA000W010 0 10 178 ⟨1310720000,⟨673780000,754780000⟩,⟨1071560000,1124300000⟩,⟨45218600,78998200⟩,⟨-118238900,-81949000⟩,⟨-55989200,-28775600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I178Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I179Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I179 : Rows grid tA000W010 0 10 179 180 :=
  rows_single (checked_row grid tA000W010 0 10 179 ⟨1310720000,⟨754660000,831560000⟩,⟨1013140000,1071680000⟩,⟨41246800,74179800⟩,⟨-119162300,-82936000⟩,⟨-53243700,-26629400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I179Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I180Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I180 : Rows grid tA000W010 0 10 180 181 :=
  rows_single (checked_row grid tA000W010 0 10 180 ⟨1310720000,⟨831440000,903840000⟩,⟨949220000,1013260000⟩,⟨37175600,69182800⟩,⟨-120013500,-83874000⟩,⟨-50464000,-24466400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I180Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I181Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I181 : Rows grid tA000W010 0 10 181 182 :=
  rows_single (checked_row grid tA000W010 0 10 181 ⟨1310720000,⟨903720000,971220000⟩,⟨880160000,949340000⟩,⟨33016200,64020500⟩,⟨-120790600,-84761600⟩,⟨-47655800,-22288000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I181Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I182Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I182 : Rows grid tA000W010 0 10 182 183 :=
  rows_single (checked_row grid tA000W010 0 10 182 ⟨1310720000,⟨971100000,1033360000⟩,⟨806320000,880280000⟩,⟨28775600,58702400⟩,⟨-121497400,-85597400⟩,⟨-44819100,-20098400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I182Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I183Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I183 : Rows grid tA000W010 0 10 183 184 :=
  rows_single (checked_row grid tA000W010 0 10 183 ⟨1310720000,⟨1033240000,1089880000⟩,⟨728120000,806440000⟩,⟨24466400,53243700⟩,⟨-122130100,-86382800⟩,⟨-41953900,-17894800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I183Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I184Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I184 : Rows grid tA000W010 0 10 184 185 :=
  rows_single (checked_row grid tA000W010 0 10 184 ⟨1310720000,⟨1089760000,1140500000⟩,⟨645980000,728240000⟩,⟨20098400,47655800⟩,⟨-122690600,-87115000⟩,⟨-39064000,-15681400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I184Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I185Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I185 : Rows grid tA000W010 0 10 185 186 :=
  rows_single (checked_row grid tA000W010 0 10 185 ⟨1310720000,⟨1140380000,1184920000⟩,⟨560340000,646100000⟩,⟨15681400,41953900⟩,⟨-123175100,-87795400⟩,⟨-36151300,-13458200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I185Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I186Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I186 : Rows grid tA000W010 0 10 186 187 :=
  rows_single (checked_row grid tA000W010 0 10 186 ⟨1310720000,⟨1184800000,1222940000⟩,⟨471660000,560460000⟩,⟨11226600,36151300⟩,⟨-123587400,-88422600⟩,⟨-33215800,-11226600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I186Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I187Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I187 : Rows grid tA000W010 0 10 187 188 :=
  rows_single (checked_row grid tA000W010 0 10 187 ⟨1310720000,⟨1222820000,1254340000⟩,⟨380420000,471780000⟩,⟨6745200,30259400⟩,⟨-123923700,-88995200⟩,⟨-30259400,-8988000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I187Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I188Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I188 : Rows grid tA000W010 0 10 188 189 :=
  rows_single (checked_row grid tA000W010 0 10 188 ⟨1310720000,⟨1254220000,1278920000⟩,⟨287120000,380540000⟩,⟨2247000,24297200⟩,⟨-124185900,-89516000⟩,⟨-27287800,-6745200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I188Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I189Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨1,20⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I189 : Rows grid tA000W010 0 10 189 190 :=
  rows_single (checked_row grid tA000W010 0 10 189 ⟨1310720000,⟨1278800000,1296580000⟩,⟨192260000,287240000⟩,⟨-3060900,18276100⟩,⟨-124374000,-89982200⟩,⟨-24297200,-4496800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I189Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I190Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨1,20⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I190 : Rows grid tA000W010 0 10 190 191 :=
  rows_single (checked_row grid tA000W010 0 10 190 ⟨1310720000,⟨1296460000,1307220000⟩,⟨96360000,192380000⟩,⟨-9165600,12209400⟩,⟨-124486100,-90395200⟩,⟨-21293300,-2247000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I190Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I191Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨1,21⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I191 : Rows grid tA000W010 0 10 191 192 :=
  rows_single (checked_row grid tA000W010 0 10 191 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-60000,96480000⟩,⟨-15247500,6114200⟩,⟨-124518400,-90752200⟩,⟨-18276100,5700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I191Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B176T178 : Rows grid tA000W010 0 10 176 178 :=
  rows_join (l:=176) (m:=177) (u:=178) rA000W010I176 rA000W010I177
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B178T180 : Rows grid tA000W010 0 10 178 180 :=
  rows_join (l:=178) (m:=179) (u:=180) rA000W010I178 rA000W010I179
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B180T182 : Rows grid tA000W010 0 10 180 182 :=
  rows_join (l:=180) (m:=181) (u:=182) rA000W010I180 rA000W010I181
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B182T184 : Rows grid tA000W010 0 10 182 184 :=
  rows_join (l:=182) (m:=183) (u:=184) rA000W010I182 rA000W010I183
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B184T186 : Rows grid tA000W010 0 10 184 186 :=
  rows_join (l:=184) (m:=185) (u:=186) rA000W010I184 rA000W010I185
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B186T188 : Rows grid tA000W010 0 10 186 188 :=
  rows_join (l:=186) (m:=187) (u:=188) rA000W010I186 rA000W010I187
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B188T190 : Rows grid tA000W010 0 10 188 190 :=
  rows_join (l:=188) (m:=189) (u:=190) rA000W010I188 rA000W010I189
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B190T192 : Rows grid tA000W010 0 10 190 192 :=
  rows_join (l:=190) (m:=191) (u:=192) rA000W010I190 rA000W010I191
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B176T180 : Rows grid tA000W010 0 10 176 180 :=
  rows_join (l:=176) (m:=178) (u:=180) blockA000W010I176B176T178 blockA000W010I176B178T180
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B180T184 : Rows grid tA000W010 0 10 180 184 :=
  rows_join (l:=180) (m:=182) (u:=184) blockA000W010I176B180T182 blockA000W010I176B182T184
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B184T188 : Rows grid tA000W010 0 10 184 188 :=
  rows_join (l:=184) (m:=186) (u:=188) blockA000W010I176B184T186 blockA000W010I176B186T188
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B188T192 : Rows grid tA000W010 0 10 188 192 :=
  rows_join (l:=188) (m:=190) (u:=192) blockA000W010I176B188T190 blockA000W010I176B190T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B176T184 : Rows grid tA000W010 0 10 176 184 :=
  rows_join (l:=176) (m:=180) (u:=184) blockA000W010I176B176T180 blockA000W010I176B180T184
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I176B184T192 : Rows grid tA000W010 0 10 184 192 :=
  rows_join (l:=184) (m:=188) (u:=192) blockA000W010I176B184T188 blockA000W010I176B188T192
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W010I176 : Rows grid tA000W010 0 10 176 192 :=
  rows_join (l:=176) (m:=184) (u:=192) blockA000W010I176B176T184 blockA000W010I176B184T192
end EHP.Certificates.SexticProjectedPhase.F350_475
end
section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I208Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I208 : Rows grid tA000W010 0 10 208 209 :=
  rows_single (checked_row grid tA000W010 0 10 208 ⟨1310720000,⟨411080000,501640000⟩,⟨-1244620000,-1210880000⟩,⟨-101809600,-64871800⟩,⟨-120013500,-83874000⟩,⟨24466400,50464000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I208Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I209Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I209 : Rows grid tA000W010 0 10 209 210 :=
  rows_single (checked_row grid tA000W010 0 10 209 ⟨1310720000,⟨318400000,411200000⟩,⟨-1271480000,-1244500000⟩,⟨-105204900,-67977000⟩,⟨-119162300,-82936000⟩,⟨26629400,53243700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I209Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I210Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I210 : Rows grid tA000W010 0 10 210 211 :=
  rows_single (checked_row grid tA000W010 0 10 210 ⟨1310720000,⟨224020000,318520000⟩,⟨-1291480000,-1271360000⟩,⟨-108347500,-70919800⟩,⟨-118238900,-81949000⟩,⟨28775600,55989200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I210Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I211Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I211 : Rows grid tA000W010 0 10 211 212 :=
  rows_single (checked_row grid tA000W010 0 10 211 ⟨1310720000,⟨128400000,224140000⟩,⟨-1304460000,-1291360000⟩,⟨-111227900,-73690400⟩,⟨-117245200,-80911600⟩,⟨30905000,58702400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I211Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I212Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I212 : Rows grid tA000W010 0 10 212 213 :=
  rows_single (checked_row grid tA000W010 0 10 212 ⟨1310720000,⟨32100000,128520000⟩,⟨-1310380000,-1304340000⟩,⟨-113840400,-76283200⟩,⟨-116179300,-79826600⟩,⟨33016200,61379500⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I212Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I213Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I213 : Rows grid tA000W010 0 10 213 214 :=
  rows_single (checked_row grid tA000W010 0 10 213 ⟨1310720000,⟨-64360000,32220000⟩,⟨-1310720000,-1309080000⟩,⟨-116179300,-78692600⟩,⟨-115045000,-78692600⟩,⟨35106400,64020500⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I213Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I214Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I214 : Rows grid tA000W010 0 10 214 215 :=
  rows_single (checked_row grid tA000W010 0 10 214 ⟨1310720000,⟨-160500000,-64240000⟩,⟨-1309200000,-1300800000⟩,⟨-118238900,-80911600⟩,⟨-113840400,-77511000⟩,⟨37175600,66621600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I214Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I215Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I215 : Rows grid tA000W010 0 10 215 216 :=
  rows_single (checked_row grid tA000W010 0 10 215 ⟨1310720000,⟨-255760000,-160380000⟩,⟨-1300920000,-1285460000⟩,⟨-120013500,-82936000⟩,⟨-112567400,-76283200⟩,⟨39223800,69182800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I215Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I216Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I216 : Rows grid tA000W010 0 10 216 217 :=
  rows_single (checked_row grid tA000W010 0 10 216 ⟨1310720000,⟨-349640000,-255640000⟩,⟨-1285580000,-1263180000⟩,⟨-121497400,-84761600⟩,⟨-111227900,-75009200⟩,⟨41246800,71704100⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I216Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I217Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I217 : Rows grid tA000W010 0 10 217 218 :=
  rows_single (checked_row grid tA000W010 0 10 217 ⟨1310720000,⟨-441620000,-349520000⟩,⟨-1263300000,-1234040000⟩,⟨-122690600,-86382800⟩,⟨-109820000,-73690400⟩,⟨43246000,74179800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I217Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I218Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I218 : Rows grid tA000W010 0 10 218 219 :=
  rows_single (checked_row grid tA000W010 0 10 218 ⟨1310720000,⟨-531200000,-441500000⟩,⟨-1234160000,-1198200000⟩,⟨-123587400,-87795400⟩,⟨-108347500,-72326800⟩,⟨45218600,76611800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I218Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I219Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I219 : Rows grid tA000W010 0 10 219 220 :=
  rows_single (checked_row grid tA000W010 0 10 219 ⟨1310720000,⟨-617920000,-531080000⟩,⟨-1198320000,-1155880000⟩,⟨-124185900,-88995200⟩,⟨-106808500,-70919800⟩,⟨47164600,78998200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I219Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I220Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I220 : Rows grid tA000W010 0 10 220 221 :=
  rows_single (checked_row grid tA000W010 0 10 220 ⟨1310720000,⟨-701280000,-617800000⟩,⟨-1156000000,-1107300000⟩,⟨-124486100,-89982200⟩,⟨-105204900,-69469400⟩,⟨49081200,81337100⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I220Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I221Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I221 : Rows grid tA000W010 0 10 221 222 :=
  rows_single (checked_row grid tA000W010 0 10 221 ⟨1310720000,⟨-780840000,-701160000⟩,⟨-1107420000,-1052720000⟩,⟨-124518400,-90752200⟩,⟨-103538600,-67977000⟩,⟨50968400,83626600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I221Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I222Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I222 : Rows grid tA000W010 0 10 222 223 :=
  rows_single (checked_row grid tA000W010 0 10 222 ⟨1310720000,⟨-856180000,-780720000⟩,⟨-1052840000,-992420000⟩,⟨-124518400,-91303800⟩,⟨-101809600,-66445400⟩,⟨52826200,85864800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I222Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I223Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I223 : Rows grid tA000W010 0 10 223 224 :=
  rows_single (checked_row grid tA000W010 0 10 223 ⟨1310720000,⟨-926860000,-856060000⟩,⟨-992540000,-926740000⟩,⟨-124518400,-91056000⟩,⟨-100019800,-64871800⟩,⟨54650400,88051700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I223Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B208T210 : Rows grid tA000W010 0 10 208 210 :=
  rows_join (l:=208) (m:=209) (u:=210) rA000W010I208 rA000W010I209
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B210T212 : Rows grid tA000W010 0 10 210 212 :=
  rows_join (l:=210) (m:=211) (u:=212) rA000W010I210 rA000W010I211
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B212T214 : Rows grid tA000W010 0 10 212 214 :=
  rows_join (l:=212) (m:=213) (u:=214) rA000W010I212 rA000W010I213
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B214T216 : Rows grid tA000W010 0 10 214 216 :=
  rows_join (l:=214) (m:=215) (u:=216) rA000W010I214 rA000W010I215
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B216T218 : Rows grid tA000W010 0 10 216 218 :=
  rows_join (l:=216) (m:=217) (u:=218) rA000W010I216 rA000W010I217
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B218T220 : Rows grid tA000W010 0 10 218 220 :=
  rows_join (l:=218) (m:=219) (u:=220) rA000W010I218 rA000W010I219
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B220T222 : Rows grid tA000W010 0 10 220 222 :=
  rows_join (l:=220) (m:=221) (u:=222) rA000W010I220 rA000W010I221
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B222T224 : Rows grid tA000W010 0 10 222 224 :=
  rows_join (l:=222) (m:=223) (u:=224) rA000W010I222 rA000W010I223
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B208T212 : Rows grid tA000W010 0 10 208 212 :=
  rows_join (l:=208) (m:=210) (u:=212) blockA000W010I208B208T210 blockA000W010I208B210T212
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B212T216 : Rows grid tA000W010 0 10 212 216 :=
  rows_join (l:=212) (m:=214) (u:=216) blockA000W010I208B212T214 blockA000W010I208B214T216
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B216T220 : Rows grid tA000W010 0 10 216 220 :=
  rows_join (l:=216) (m:=218) (u:=220) blockA000W010I208B216T218 blockA000W010I208B218T220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B220T224 : Rows grid tA000W010 0 10 220 224 :=
  rows_join (l:=220) (m:=222) (u:=224) blockA000W010I208B220T222 blockA000W010I208B222T224
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B208T216 : Rows grid tA000W010 0 10 208 216 :=
  rows_join (l:=208) (m:=212) (u:=216) blockA000W010I208B208T212 blockA000W010I208B212T216
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I208B216T224 : Rows grid tA000W010 0 10 216 224 :=
  rows_join (l:=216) (m:=220) (u:=224) blockA000W010I208B216T220 blockA000W010I208B220T224
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W010I208 : Rows grid tA000W010 0 10 208 224 :=
  rows_join (l:=208) (m:=216) (u:=224) blockA000W010I208B208T216 blockA000W010I208B216T224
end EHP.Certificates.SexticProjectedPhase.F350_475
end
