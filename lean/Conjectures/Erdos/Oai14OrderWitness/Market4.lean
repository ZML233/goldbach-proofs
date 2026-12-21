import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Crops09
import Conjectures.Erdos.Oai14OrderWitness.Crops10
import Conjectures.Erdos.Oai14OrderWitness.Crops11
/-
SPDX-License-Identifier: Apache-2.0

Selection of size intervals for residual coefficients.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def crops4 : List Nat := [c4z0.val,c4z1.val,c4z2.val,c4z3.val,c4z4.val,c4z5.val,c4z6.val,c4z7.val,c4z8.val,c4z9.val]

def b4x0Code := bucket crops4 4 0 0x180001800070a0070a006560065600575005750050400504004e5004e5003990039900400004000037e0037e0025800258 1
set_option maxRecDepth 5000 in
def b4x0 : Cache b4x0Code := fromSum (Eq.refl (1+b4x0Code))

def b4x1Code := bucket crops4 4 1 0x180001800070a0070a006560065600575005750050400504004e5004e5003990039900400004000037e0037e0025800258 1
set_option maxRecDepth 5000 in
def b4x1 : Cache b4x1Code := fromSum (Eq.refl (1+b4x1Code))

def b4x2Code := bucket crops4 4 2 0x180001800070a0070a006560065600575005750050400504004e5004e5003990039900400004000037f0037e0025900258 1
set_option maxRecDepth 5000 in
def b4x2 : Cache b4x2Code := fromSum (Eq.refl (1+b4x2Code))

def b4x3Code := bucket crops4 4 3 0x180001800070a0070a006560065600575005750050400504004e5004e50039a0039900401004000037f0037f0025900259 1
set_option maxRecDepth 5000 in
def b4x3 : Cache b4x3Code := fromSum (Eq.refl (1+b4x3Code))

def b4x4Code := bucket crops4 4 4 0x180001800070a0070a006560065600575005750050400504004e6004e50039b0039a0040100401003800037f0025a00259 2
set_option maxRecDepth 5000 in
def b4x4 : Cache b4x4Code := fromSum (Eq.refl (1+b4x4Code))

def b4x5Code := bucket crops4 4 5 0x180001800070a0070a006560065600575005750050600504004e6004e60039c0039b004020040100381003800025c0025a 3
set_option maxRecDepth 5000 in
def b4x5 : Cache b4x5Code := fromSum (Eq.refl (1+b4x5Code))

def b4x6Code := bucket crops4 4 6 0x180001800070a0070a006560065600577005750050600506004e8004e60039d0039c004040040200382003810025d0025c 4
set_option maxRecDepth 5000 in
def b4x6 : Cache b4x6Code := fromSum (Eq.refl (1+b4x6Code))

def b4x7Code := bucket crops4 4 7 0x180001800070a0070a006580065600577005770050800506004eb004e80039e0039d004050040400383003820025f0025d 4
set_option maxRecDepth 5000 in
def b4x7 : Cache b4x7Code := fromSum (Eq.refl (1+b4x7Code))

def b4x8Code := bucket crops4 4 8 0x180001800070b0070a00659006580057a005770050a00508004ed004eb0039f0039e00407004050038600383002610025f 5
set_option maxRecDepth 5000 in
def b4x8 : Cache b4x8Code := fromSum (Eq.refl (1+b4x8Code))

def b4x9Code := bucket crops4 4 9 0x180001800070d0070b0065b006590057e0057a0050c0050a004ee004ed003a30039f004090040700389003860026400261 5
set_option maxRecDepth 5000 in
def b4x9 : Cache b4x9Code := fromSum (Eq.refl (1+b4x9Code))

def b4x10Code := bucket crops4 4 10 0x18000180007100070d0065f0065b005810057e005100050c004f0004ee003a7003a30040d004090038c003890026a00264 6
set_option maxRecDepth 5000 in
def b4x10 : Cache b4x10Code := fromSum (Eq.refl (1+b4x10Code))

def b4x11Code := bucket crops4 4 11 0x181001800071400710006630065f00586005810051400510004f4004f0003ac003a7004140040d003920038c0026f0026a 6
set_option maxRecDepth 5000 in
def b4x11 : Cache b4x11Code := fromSum (Eq.refl (1+b4x11Code))

def b4x12Code := bucket crops4 4 12 0x183001810071a0071400669006630058a005860051a00514004fb004f4003b5003ac0041b004140039900392002790026f 6
set_option maxRecDepth 5000 in
def b4x12 : Cache b4x12Code := fromSum (Eq.refl (1+b4x12Code))

def b4x13Code := bucket crops4 4 13 0x18600183007210071a0067100669005900058a005240051a00505004fb003bf003b5004260041b003a6003990028300279 7
set_option maxRecDepth 5000 in
def b4x13 : Cache b4x13Code := fromSum (Eq.refl (1+b4x13Code))

def b4x14Code := bucket crops4 4 14 0x18c001860072a007210067a006710059b0059000530005240051300505003d0003bf0043100426003b5003a60029800283 7
set_option maxRecDepth 5000 in
def b4x14 : Cache b4x14Code := fromSum (Eq.refl (1+b4x14Code))

def b4x15Code := bucket crops4 4 15 0x1950018c007350072a006880067a005ab0059b00541005300052600513003e2003d00044800431003cb003b5002ac00298 8
set_option maxRecDepth 5000 in
def b4x15 : Cache b4x15Code := fromSum (Eq.refl (1+b4x15Code))

def b4x16Code := bucket crops4 4 16 0x1a00019500746007350069b00688005c3005ab00557005410054100526003ff003e20045e00448003e4003cb002cb002ac 8
set_option maxRecDepth 5000 in
def b4x16 : Cache b4x16Code := fromSum (Eq.refl (1+b4x16Code))

def b4x17Code := bucket crops4 4 17 0x1b0001a00075e00746006b50069b005e3005c30057c005570055d0054100420003ff004830045e00407003e4002f3002cb 9
set_option maxRecDepth 5000 in
def b4x17 : Cache b4x17Code := fromSum (Eq.refl (1+b4x17Code))

def b4x18Code := bucket crops4 4 18 0x1c6001b00077e0075e006d9006b500614005e3005a40057c005860055d0045000420004b200483004350040700328002f3 9
set_option maxRecDepth 5000 in
def b4x18 : Cache b4x18Code := fromSum (Eq.refl (1+b4x18Code))

def b4x19Code := bucket crops4 4 19 0x1e2001c6007b00077e00710006d90064900614005db005a4005bf005860048f00450004f3004b200473004350036d00328 10
set_option maxRecDepth 5000 in
def b4x19 : Cache b4x19Code := fromSum (Eq.refl (1+b4x19Code))

def b4x20Code := bucket crops4 4 20 0x20b001e2007ef007b00075900710006900064900629005db00608005bf004e80048f00545004f3004ce00473003ca0036d 10
set_option maxRecDepth 5000 in
def b4x20 : Cache b4x20Code := fromSum (Eq.refl (1+b4x20Code))

def b4x21Code := bucket crops4 4 21 0x2440020b0084b007ef007b200759006f00069000692006290066b0060800563004e8005b30054500549004ce0044e003ca 11
set_option maxRecDepth 5000 in
def b4x21 : Cache b4x21Code := fromSum (Eq.refl (1+b4x21Code))

def b4x22Code := bucket crops4 4 22 0x29500244008bf0084b00830007b200772006f00071c00692006f40066b00608005630064f005b3005e800549005020044e 11
set_option maxRecDepth 5000 in
def b4x22 : Cache b4x22Code := fromSum (Eq.refl (1+b4x22Code))

def b4x23Code := bucket crops4 4 23 0x305002950095d008bf008d4008300082200772007d40071c007b8006f4006e100608007240064f006c3005e8005f500502 11
set_option maxRecDepth 5000 in
def b4x23 : Cache b4x23Code := fromSum (Eq.refl (1+b4x23Code))

def b4x24Code := bucket crops4 4 24 0x3a30030500a290095d009b4008d40091000822008d7007d4008bc007b800808006e10084100724007eb006c300738005f5 12
set_option maxRecDepth 5000 in
def b4x24 : Cache b4x24Code := fromSum (Eq.refl (1+b4x24Code))

def b4x25Code := bucket crops4 4 25 0x477003a300b4100a2900ada009b400a5d0091000a39008d700a18008bc0099600808009b90084100976007eb008df00738 12
set_option maxRecDepth 5000 in
def b4x25 : Cache b4x25Code := fromSum (Eq.refl (1+b4x25Code))

def b4x26Code := bucket crops4 4 26 0x5920047700cbd00b4100c7500ada00c2100a5d00c0900a3900bfc00a1800b9a0099600bae009b900b870097600b21008df 13
set_option maxRecDepth 5000 in
def b4x26 : Cache b4x26Code := fromSum (Eq.refl (1+b4x26Code))

def b4x27Code := bucket crops4 4 27 0x7130059200ebd00cbd00ea400c7500e8100c2100e7e00c0900e7300bfc00e5200b9a00e5600bae00e4700b8700e2700b21 13
set_option maxRecDepth 5000 in
def b4x27 : Cache b4x27Code := fromSum (Eq.refl (1+b4x27Code))

def b4x28Code := bucket crops4 4 28 0x800007130100000ebd0100000ea40100000e810100000e7e0100000e730100000e520100000e560100000e470100000e27 12
set_option maxRecDepth 5000 in
def b4x28 : Cache b4x28Code := fromSum (Eq.refl (1+b4x28Code))

def bank4 : List Nat := [b4x0.val,b4x1.val,b4x2.val,b4x3.val,b4x4.val,b4x5.val,b4x6.val,b4x7.val,b4x8.val,b4x9.val,b4x10.val,b4x11.val,b4x12.val,b4x13.val,b4x14.val,b4x15.val,b4x16.val,b4x17.val,b4x18.val,b4x19.val,b4x20.val,b4x21.val,b4x22.val,b4x23.val,b4x24.val,b4x25.val,b4x26.val,b4x27.val,b4x28.val]

end
end OrderTriple.Witness
