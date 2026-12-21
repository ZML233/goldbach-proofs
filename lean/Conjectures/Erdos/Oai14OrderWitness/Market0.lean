import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Crops08
/-
SPDX-License-Identifier: Apache-2.0

Selection of size intervals for residual coefficients.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def crops0 : List Nat := [c0z0.val,c0z1.val,c0z2.val,c0z3.val,c0z4.val,c0z5.val,c0z6.val]

def b0x0Code := bucket crops0 0 0 0x45f0045f0028d0028d002360023600636006360026200262004e8004e80030b0030a 0
set_option maxRecDepth 5000 in
def b0x0 : Cache b0x0Code := fromSum (Eq.refl (1+b0x0Code))

def b0x1Code := bucket crops0 0 1 0x45f0045f0028d0028d002360023600636006360026200262004e8004e80030b0030b 1
set_option maxRecDepth 5000 in
def b0x1 : Cache b0x1Code := fromSum (Eq.refl (1+b0x1Code))

def b0x2Code := bucket crops0 0 2 0x45f0045f0028d0028d002360023600636006360026300262004e8004e80030b0030b 0
set_option maxRecDepth 5000 in
def b0x2 : Cache b0x2Code := fromSum (Eq.refl (1+b0x2Code))

def b0x3Code := bucket crops0 0 3 0x45f0045f0028d0028d002370023600637006360026300263004e8004e80030b0030b 1
set_option maxRecDepth 5000 in
def b0x3 : Cache b0x3Code := fromSum (Eq.refl (1+b0x3Code))

def b0x4Code := bucket crops0 0 4 0x45f0045f0028d0028d002380023700637006370026300263004e8004e80030b0030b 0
set_option maxRecDepth 5000 in
def b0x4 : Cache b0x4Code := fromSum (Eq.refl (1+b0x4Code))

def b0x5Code := bucket crops0 0 5 0x45f0045f0028e0028d002380023800637006370026300263004e8004e80030c0030b 1
set_option maxRecDepth 5000 in
def b0x5 : Cache b0x5Code := fromSum (Eq.refl (1+b0x5Code))

def b0x6Code := bucket crops0 0 6 0x45f0045f0028f0028e002380023800637006370026300263004e8004e80030d0030c 1
set_option maxRecDepth 5000 in
def b0x6 : Cache b0x6Code := fromSum (Eq.refl (1+b0x6Code))

def b0x7Code := bucket crops0 0 7 0x45f0045f002910028f002380023800637006370026300263004e8004e80030e0030d 2
set_option maxRecDepth 5000 in
def b0x7 : Cache b0x7Code := fromSum (Eq.refl (1+b0x7Code))

def b0x8Code := bucket crops0 0 8 0x4600045f0029100291002380023800638006370026400263004e9004e8003100030e 3
set_option maxRecDepth 5000 in
def b0x8 : Cache b0x8Code := fromSum (Eq.refl (1+b0x8Code))

def b0x9Code := bucket crops0 0 9 0x461004600029100291002390023800638006380026600264004ea004e90031100310 3
set_option maxRecDepth 5000 in
def b0x9 : Cache b0x9Code := fromSum (Eq.refl (1+b0x9Code))

def b0x10Code := bucket crops0 0 10 0x4620046100291002910023c002390063a006380026800266004ea004ea0031400311 4
set_option maxRecDepth 5000 in
def b0x10 : Cache b0x10Code := fromSum (Eq.refl (1+b0x10Code))

def b0x11Code := bucket crops0 0 11 0x4640046200292002910023e0023c0063d0063a0026a00268004ea004ea0031600314 4
set_option maxRecDepth 5000 in
def b0x11 : Cache b0x11Code := fromSum (Eq.refl (1+b0x11Code))

def b0x12Code := bucket crops0 0 12 0x465004640029600292002420023e0063f0063d0026e0026a004ee004ea0031900316 5
set_option maxRecDepth 5000 in
def b0x12 : Cache b0x12Code := fromSum (Eq.refl (1+b0x12Code))

def b0x13Code := bucket crops0 0 13 0x466004650029b002960024600242006420063f002700026e004ef004ee0031e00319 5
set_option maxRecDepth 5000 in
def b0x13 : Cache b0x13Code := fromSum (Eq.refl (1+b0x13Code))

def b0x14Code := bucket crops0 0 14 0x46900466002a30029b0024c0024600644006420027400270004f3004ef003230031e 5
set_option maxRecDepth 5000 in
def b0x14 : Cache b0x14Code := fromSum (Eq.refl (1+b0x14Code))

def b0x15Code := bucket crops0 0 15 0x46e00469002aa002a3002510024c0064a006440027b00274004f8004f30032b00323 6
set_option maxRecDepth 5000 in
def b0x15 : Cache b0x15Code := fromSum (Eq.refl (1+b0x15Code))

def b0x16Code := bucket crops0 0 16 0x4760046e002b4002aa0025c002510064f0064a002820027b004fe004f8003370032b 6
set_option maxRecDepth 5000 in
def b0x16 : Cache b0x16Code := fromSum (Eq.refl (1+b0x16Code))

def b0x17Code := bucket crops0 0 17 0x48000476002bf002b4002660025c006580064f0028d0028200507004fe0034600337 7
set_option maxRecDepth 5000 in
def b0x17 : Cache b0x17Code := fromSum (Eq.refl (1+b0x17Code))

def b0x18Code := bucket crops0 0 18 0x48e00480002cc002bf002750026600665006580029d0028d00517005070035800346 7
set_option maxRecDepth 5000 in
def b0x18 : Cache b0x18Code := fromSum (Eq.refl (1+b0x18Code))

def b0x19Code := bucket crops0 0 19 0x49e0048e002e3002cc0028c002750067600665002b30029d00529005170037200358 8
set_option maxRecDepth 5000 in
def b0x19 : Cache b0x19Code := fromSum (Eq.refl (1+b0x19Code))

def b0x20Code := bucket crops0 0 20 0x4b80049e002ff002e3002ac0028c0068d00676002d2002b300543005290039400372 8
set_option maxRecDepth 5000 in
def b0x20 : Cache b0x20Code := fromSum (Eq.refl (1+b0x20Code))

def b0x21Code := bucket crops0 0 21 0x4d3004b80032a002ff002d6002ac006ae0068d002fa002d20056800543003bf00394 9
set_option maxRecDepth 5000 in
def b0x21 : Cache b0x21Code := fromSum (Eq.refl (1+b0x21Code))

def b0x22Code := bucket crops0 0 22 0x4fb004d3003630032a0030f002d6006d8006ae00334002fa0059300568003f7003bf 9
set_option maxRecDepth 5000 in
def b0x22 : Cache b0x22Code := fromSum (Eq.refl (1+b0x22Code))

def b0x23Code := bucket crops0 0 23 0x534004fb003b0003630035e0030f00710006d80037d00334005c20059300445003f7 9
set_option maxRecDepth 5000 in
def b0x23 : Cache b0x23Code := fromSum (Eq.refl (1+b0x23Code))

def b0x24Code := bucket crops0 0 24 0x582005340041d003b0003c10035e0075a00710003dd0037d00614005c2004a600445 10
set_option maxRecDepth 5000 in
def b0x24 : Cache b0x24Code := fromSum (Eq.refl (1+b0x24Code))

def b0x25Code := bucket crops0 0 25 0x5e800582004a50041d00449003c1007ba0075a0046a003dd0067f006140052b004a6 10
set_option maxRecDepth 5000 in
def b0x25 : Cache b0x25Code := fromSum (Eq.refl (1+b0x25Code))

def b0x26Code := bucket crops0 0 26 0x675005e800562004a5004fa004490083f007ba005130046a007090067f005da0052b 11
set_option maxRecDepth 5000 in
def b0x26 : Cache b0x26Code := fromSum (Eq.refl (1+b0x26Code))

def b0x27Code := bucket crops0 0 27 0x739006750065a00562005e9004fa008e20083f0060000513007cb00709006c3005da 11
set_option maxRecDepth 5000 in
def b0x27 : Cache b0x27Code := fromSum (Eq.refl (1+b0x27Code))

def b0x28Code := bucket crops0 0 28 0x837007390079e0065a0072b005e9009c5008e20073e00600008d2007cb007f4006c3 11
set_option maxRecDepth 5000 in
def b0x28 : Cache b0x28Code := fromSum (Eq.refl (1+b0x28Code))

def b0x29Code := bucket crops0 0 29 0x9a800837009430079e008ea0072b00af0009c5008e80073e00a2e008d200986007f4 12
set_option maxRecDepth 5000 in
def b0x29 : Cache b0x29Code := fromSum (Eq.refl (1+b0x29Code))

def b0x30Code := bucket crops0 0 30 0xbab009a800b580094300b24008ea00c8a00af000b25008e800c0700a2e00b9800986 12
set_option maxRecDepth 5000 in
def b0x30 : Cache b0x30Code := fromSum (Eq.refl (1+b0x30Code))

def b0x31Code := bucket crops0 0 31 0xe5c00bab00e3100b5800e2a00b2400ead00c8a00e2400b2500e7a00c0700e5300b98 13
set_option maxRecDepth 5000 in
def b0x31 : Cache b0x31Code := fromSum (Eq.refl (1+b0x31Code))

def b0x32Code := bucket crops0 0 32 0x100000e5c0100000e310100000e2a0100000ead0100000e240100000e7a0100000e53 12
set_option maxRecDepth 5000 in
def b0x32 : Cache b0x32Code := fromSum (Eq.refl (1+b0x32Code))

def bank0 : List Nat := [b0x0.val,b0x1.val,b0x2.val,b0x3.val,b0x4.val,b0x5.val,b0x6.val,b0x7.val,b0x8.val,b0x9.val,b0x10.val,b0x11.val,b0x12.val,b0x13.val,b0x14.val,b0x15.val,b0x16.val,b0x17.val,b0x18.val,b0x19.val,b0x20.val,b0x21.val,b0x22.val,b0x23.val,b0x24.val,b0x25.val,b0x26.val,b0x27.val,b0x28.val,b0x29.val,b0x30.val,b0x31.val,b0x32.val]

end
end OrderTriple.Witness
