import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Market1
/-
SPDX-License-Identifier: Apache-2.0

Products along consecutive diagonals of the exponent grid.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def p1x59y46BaseCode := columnSpan 1 59 46 0x1ae00156002000080021d001ae0020000c0021e001ae0020000c002aa0021d00100001002ab0021e001000010035c002aa001000040035c002ab00100004 bank1 7
set_option maxRecDepth 12000 in
def p1x59y46Base : Cache p1x59y46BaseCode := fromSum (Eq.refl (1+p1x59y46BaseCode))

def p1x59y46Code := polish 1 59 14 p1x59y46Base.val
set_option maxRecDepth 8000 in
def p1x59y46 : Cache p1x59y46Code := fromSum (Eq.refl (1+p1x59y46Code))

def p1x59y53BaseCode := columnSpan 1 59 53 0xaa0008700400013000ab0008800400013000d7000aa00400017000d7000ab004000170010f000d7002000000010f000d700200000001550010f00200008001560010f00200008001ae0015500200008 bank1 9
set_option maxRecDepth 12000 in
def p1x59y53Base : Cache p1x59y53BaseCode := fromSum (Eq.refl (1+p1x59y53BaseCode))

def p1x59y53Code := polish 1 59 14 p1x59y53Base.val
set_option maxRecDepth 8000 in
def p1x59y53 : Cache p1x59y53Code := fromSum (Eq.refl (1+p1x59y53Code))

def p1x59y62BaseCode := columnSpan 1 59 62 0x2b0002200ff0075000350002a0080000c000360002b0080000c0004300035007f00240004400036007f00240005500043007f002e0005600044007f002e0006b000550080003d0006c000560080003d000870006b00400009000880006c00400009 bank1 11
set_option maxRecDepth 12000 in
def p1x59y62Base : Cache p1x59y62BaseCode := fromSum (Eq.refl (1+p1x59y62BaseCode))

def p1x59y62Code := polish 1 59 14 p1x59y62Base.val
set_option maxRecDepth 8000 in
def p1x59y62 : Cache p1x59y62Code := fromSum (Eq.refl (1+p1x59y62Code))

def p1x59y73BaseCode := columnSpan 1 59 73 0x60000503ea01c2000070000603ea01c2000080000601ee0022000090000701ee00220000a0000801f500740000b0000901f500740000d0000a01f700b20000e0000b01f700b2000110000d01fb00e5000110000e01fb00e5000150001100fb001a000160001100fb001a0001b0001500fe00370001b0001600fe0037000220001b0100005f000220001b0100005f0002a0002200ff0075 bank1 17
set_option maxRecDepth 12000 in
def p1x59y73Base : Cache p1x59y73BaseCode := fromSum (Eq.refl (1+p1x59y73BaseCode))

def p1x59y73Code := polish 1 59 14 p1x59y73Base.val
set_option maxRecDepth 8000 in
def p1x59y73 : Cache p1x59y73Code := fromSum (Eq.refl (1+p1x59y73Code))

def p1x59y90BaseCode := columnSpan 1 59 90 0x129600a40000100000129600a40000000000159805ad0000100001159805ad000000000017f109ef000010000117f109ef000000000019bf0d80000010000119bf0d8000000000000b3b007200001000010b3b007200000000000c5d02fd00001000010c5d02fd00001000000d44051800001000010d44051800001000010de706d000001000010de706d00000100001066f00560000200001066f0056000010000106d90196000020000206d90196000020000107190293000020000207190293000020000207550382000030000207550382000030000203870031000040000303870031000040000303c100d7000050000403c100d7000050000403d5015b000060000503d5015b bank1 30
set_option maxRecDepth 12000 in
def p1x59y90Base : Cache p1x59y90BaseCode := fromSum (Eq.refl (1+p1x59y90BaseCode))

def p1x59y90Code := polish 1 59 14 p1x59y90Base.val
set_option maxRecDepth 8000 in
def p1x59y90 : Cache p1x59y90Code := fromSum (Eq.refl (1+p1x59y90Code))

def p1x60y0BaseCode := columnSpan 1 60 0 0x35c1b2aaab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y0Base : Cache p1x60y0BaseCode := fromSum (Eq.refl (1+p1x60y0BaseCode))

def p1x60y0Code := polish 1 60 0 p1x60y0Base.val
set_option maxRecDepth 8000 in
def p1x60y0 : Cache p1x60y0Code := fromSum (Eq.refl (1+p1x60y0Code))

def p1x60y1BaseCode := columnSpan 1 60 1 0x1ae0d15555000200021ae0e155560002000221dd51ae0d0002000221dd61ae0e000200022aaaa21dd5000200022aaab21dd60002000235c1b2aaaa00010000 bank1 7
set_option maxRecDepth 12000 in
def p1x60y1Base : Cache p1x60y1BaseCode := fromSum (Eq.refl (1+p1x60y1BaseCode))

def p1x60y1Code := polish 1 60 0 p1x60y1Base.val
set_option maxRecDepth 8000 in
def p1x60y1 : Cache p1x60y1Code := fromSum (Eq.refl (1+p1x60y1Code))

def p1x60y8BaseCode := columnSpan 1 60 8 0x1555610eeb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y8Base : Cache p1x60y8BaseCode := fromSum (Eq.refl (1+p1x60y8BaseCode))

def p1x60y8Code := polish 1 60 0 p1x60y8Base.val
set_option maxRecDepth 8000 in
def p1x60y8 : Cache p1x60y8Code := fromSum (Eq.refl (1+p1x60y8Code))

def p1x60y9BaseCode := columnSpan 1 60 9 0x10eea0d7060002000210eeb0d707000200021555510eea00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x60y9Base : Cache p1x60y9BaseCode := fromSum (Eq.refl (1+p1x60y9BaseCode))

def p1x60y9Code := polish 1 60 0 p1x60y9Base.val
set_option maxRecDepth 8000 in
def p1x60y9 : Cache p1x60y9Code := fromSum (Eq.refl (1+p1x60y9Code))

def p1x60y12BaseCode := columnSpan 1 60 12 0xd7070aaab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y12Base : Cache p1x60y12BaseCode := fromSum (Eq.refl (1+p1x60y12BaseCode))

def p1x60y12Code := polish 1 60 0 p1x60y12Base.val
set_option maxRecDepth 8000 in
def p1x60y12 : Cache p1x60y12Code := fromSum (Eq.refl (1+p1x60y12Code))

def p1x60y13BaseCode := columnSpan 1 60 13 0xd7060aaaa00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y13Base : Cache p1x60y13BaseCode := fromSum (Eq.refl (1+p1x60y13BaseCode))

def p1x60y13Code := polish 1 60 0 p1x60y13Base.val
set_option maxRecDepth 8000 in
def p1x60y13 : Cache p1x60y13Code := fromSum (Eq.refl (1+p1x60y13Code))

def p1x60y14BaseCode := columnSpan 1 60 14 0xaaab0877600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y14Base : Cache p1x60y14BaseCode := fromSum (Eq.refl (1+p1x60y14BaseCode))

def p1x60y14Code := polish 1 60 0 p1x60y14Base.val
set_option maxRecDepth 8000 in
def p1x60y14 : Cache p1x60y14Code := fromSum (Eq.refl (1+p1x60y14Code))

def p1x60y15BaseCode := columnSpan 1 60 15 0x877506b83000200020877606b84000200020aaaa0877500010000 bank1 3
set_option maxRecDepth 12000 in
def p1x60y15Base : Cache p1x60y15BaseCode := fromSum (Eq.refl (1+p1x60y15BaseCode))

def p1x60y15Code := polish 1 60 0 p1x60y15Base.val
set_option maxRecDepth 8000 in
def p1x60y15 : Cache p1x60y15Code := fromSum (Eq.refl (1+p1x60y15Code))

def p1x60y18BaseCode := columnSpan 1 60 18 0x6b840555600020000 bank1 1
set_option maxRecDepth 12000 in
def p1x60y18Base : Cache p1x60y18BaseCode := fromSum (Eq.refl (1+p1x60y18BaseCode))

def p1x60y18Code := polish 1 60 14 p1x60y18Base.val
set_option maxRecDepth 8000 in
def p1x60y18 : Cache p1x60y18Code := fromSum (Eq.refl (1+p1x60y18Code))

def p1x60y19BaseCode := columnSpan 1 60 19 0x5555043ba0002000205556043bb0002000206b830555500020000 bank1 3
set_option maxRecDepth 12000 in
def p1x60y19Base : Cache p1x60y19BaseCode := fromSum (Eq.refl (1+p1x60y19BaseCode))

def p1x60y19Code := polish 1 60 14 p1x60y19Base.val
set_option maxRecDepth 8000 in
def p1x60y19 : Cache p1x60y19Code := fromSum (Eq.refl (1+p1x60y19Code))

def p1x60y22BaseCode := columnSpan 1 60 22 0x43bb035c200040001 bank1 1
set_option maxRecDepth 12000 in
def p1x60y22Base : Cache p1x60y22BaseCode := fromSum (Eq.refl (1+p1x60y22BaseCode))

def p1x60y22Code := polish 1 60 14 p1x60y22Base.val
set_option maxRecDepth 8000 in
def p1x60y22 : Cache p1x60y22Code := fromSum (Eq.refl (1+p1x60y22Code))

def p1x60y23BaseCode := columnSpan 1 60 23 0x35c202aab00010000043ba035c100040001 bank1 2
set_option maxRecDepth 12000 in
def p1x60y23Base : Cache p1x60y23BaseCode := fromSum (Eq.refl (1+p1x60y23BaseCode))

def p1x60y23Code := polish 1 60 14 p1x60y23Base.val
set_option maxRecDepth 8000 in
def p1x60y23 : Cache p1x60y23Code := fromSum (Eq.refl (1+p1x60y23Code))

def p1x60y25BaseCode := columnSpan 1 60 25 0x21de01ae10004000002aaa021dd0001000002aab021de00010000035c102aaa00010000 bank1 4
set_option maxRecDepth 12000 in
def p1x60y25Base : Cache p1x60y25BaseCode := fromSum (Eq.refl (1+p1x60y25BaseCode))

def p1x60y25Code := polish 1 60 14 p1x60y25Base.val
set_option maxRecDepth 8000 in
def p1x60y25 : Cache p1x60y25Code := fromSum (Eq.refl (1+p1x60y25Code))

def p1x60y29BaseCode := columnSpan 1 60 29 0x1ae1015550004000101ae10155600040001021dd01ae100040000 bank1 3
set_option maxRecDepth 12000 in
def p1x60y29Base : Cache p1x60y29BaseCode := fromSum (Eq.refl (1+p1x60y29BaseCode))

def p1x60y29Code := polish 1 60 14 p1x60y29Base.val
set_option maxRecDepth 8000 in
def p1x60y29 : Cache p1x60y29Code := fromSum (Eq.refl (1+p1x60y29Code))

def p1x60y32BaseCode := columnSpan 1 60 32 0x10ee00d7000080003010ef00d710008000301555010ee0004000101556010ef00040001 bank1 4
set_option maxRecDepth 12000 in
def p1x60y32Base : Cache p1x60y32BaseCode := fromSum (Eq.refl (1+p1x60y32BaseCode))

def p1x60y32Code := polish 1 60 14 p1x60y32Base.val
set_option maxRecDepth 8000 in
def p1x60y32 : Cache p1x60y32Code := fromSum (Eq.refl (1+p1x60y32Code))

def p1x60y36BaseCode := columnSpan 1 60 36 0xaaa008770008000200aab008780008000200d7000aaa0008000300d7100aab00080003 bank1 4
set_option maxRecDepth 12000 in
def p1x60y36Base : Cache p1x60y36BaseCode := fromSum (Eq.refl (1+p1x60y36BaseCode))

def p1x60y36Code := polish 1 60 14 p1x60y36Base.val
set_option maxRecDepth 8000 in
def p1x60y36 : Cache p1x60y36Code := fromSum (Eq.refl (1+p1x60y36Code))

def p1x60y40BaseCode := columnSpan 1 60 40 0x6b80055500100006006b9005560010000600877006b80008000000878006b900080000 bank1 4
set_option maxRecDepth 12000 in
def p1x60y40Base : Cache p1x60y40BaseCode := fromSum (Eq.refl (1+p1x60y40BaseCode))

def p1x60y40Code := polish 1 60 14 p1x60y40Base.val
set_option maxRecDepth 8000 in
def p1x60y40 : Cache p1x60y40Code := fromSum (Eq.refl (1+p1x60y40Code))

def p1x60y44BaseCode := columnSpan 1 60 44 0x35c002ab001000010043b0035c001000040043c0035c00100004005550043b00100005005560043c00100005 bank1 5
set_option maxRecDepth 12000 in
def p1x60y44Base : Cache p1x60y44BaseCode := fromSum (Eq.refl (1+p1x60y44BaseCode))

def p1x60y44Code := polish 1 60 14 p1x60y44Base.val
set_option maxRecDepth 8000 in
def p1x60y44 : Cache p1x60y44Code := fromSum (Eq.refl (1+p1x60y44Code))

def p1x60y49BaseCode := columnSpan 1 60 49 0x1ae00156002000080021d001ae001f00080021e001ae001f0008002aa0021d0020000c002ab0021e0020000c0035c002aa00100001 bank1 6
set_option maxRecDepth 12000 in
def p1x60y49Base : Cache p1x60y49BaseCode := fromSum (Eq.refl (1+p1x60y49BaseCode))

def p1x60y49Code := polish 1 60 14 p1x60y49Base.val
set_option maxRecDepth 8000 in
def p1x60y49 : Cache p1x60y49Code := fromSum (Eq.refl (1+p1x60y49Code))

def p1x60y55BaseCode := columnSpan 1 60 55 0xd7000aa003f0013000d7000ab003f00130010f000d7004000170010f000d700400017001550010f001f0000001560010f001f0000001ae0015500200008 bank1 7
set_option maxRecDepth 12000 in
def p1x60y55Base : Cache p1x60y55BaseCode := fromSum (Eq.refl (1+p1x60y55BaseCode))

def p1x60y55Code := polish 1 60 14 p1x60y55Base.val
set_option maxRecDepth 8000 in
def p1x60y55 : Cache p1x60y55Code := fromSum (Eq.refl (1+p1x60y55Code))

def p1x60y62BaseCode := columnSpan 1 60 62 0x44000360079000c0005500043007a00240005600044007a00240006b00055007a002e0006c00056007a002e000870006b007f003d000880006c007f003d000aa00087003f0009000ab00088003f0009 bank1 9
set_option maxRecDepth 12000 in
def p1x60y62Base : Cache p1x60y62BaseCode := fromSum (Eq.refl (1+p1x60y62BaseCode))

def p1x60y62Code := polish 1 60 14 p1x60y62Base.val
set_option maxRecDepth 8000 in
def p1x60y62 : Cache p1x60y62Code := fromSum (Eq.refl (1+p1x60y62Code))

def p1x60y71BaseCode := columnSpan 1 60 71 0xd0000a018b00740000e0000b018b0074000110000d01a600b2000110000e01a600b2000150001101ba00e5000160001101ba00e50001b0001500d2001a0001b0001600d2001a000220001b00da0037000220001b00da00370002a0002200ec005f0002b0002200ec005f000350002a00f20075000360002b00f2007500043000350079000c bank1 15
set_option maxRecDepth 12000 in
def p1x60y71Base : Cache p1x60y71BaseCode := fromSum (Eq.refl (1+p1x60y71BaseCode))

def p1x60y71Code := polish 1 60 14 p1x60y71Base.val
set_option maxRecDepth 8000 in
def p1x60y71 : Cache p1x60y71Code := fromSum (Eq.refl (1+p1x60y71Code))

def p1x60y86BaseCode := columnSpan 1 60 86 0x1a9d1a9d00001000001a9d1a9d000000000000a400a4000010000100a400a4000000000005ad05ad000010000105ad05ad000000000009ef09ef000010000109ef09ef00000000000d800d8000001000010d800d800000000000007200720000100001007200720000100000048a02fd0000100001048a02fd0000100001084e05180000100001084e0518000010000109b906d0000020000109b906d0000010000103230056000020000203230056000020000104140196000020000204140196000020000204df0293000030000204df0293000030000205b20382000040000305b203820000400003022c00310000500004022c0031000050000402a000d7000060000502a000d7000060000502ef015b000070000602ef015b0000800006033001c20000900007033001c20000a00008015e00220000b00009015e0022 bank1 36
set_option maxRecDepth 12000 in
def p1x60y86Base : Cache p1x60y86BaseCode := fromSum (Eq.refl (1+p1x60y86BaseCode))

def p1x60y86Code := polish 1 60 14 p1x60y86Base.val
set_option maxRecDepth 8000 in
def p1x60y86 : Cache p1x60y86Code := fromSum (Eq.refl (1+p1x60y86Code))

def p1x61y0BaseCode := columnSpan 1 61 0 0x43bab35c1b00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y0Base : Cache p1x61y0BaseCode := fromSum (Eq.refl (1+p1x61y0BaseCode))

def p1x61y0Code := polish 1 61 0 p1x61y0Base.val
set_option maxRecDepth 8000 in
def p1x61y0 : Cache p1x61y0Code := fromSum (Eq.refl (1+p1x61y0Code))

def p1x61y1BaseCode := columnSpan 1 61 1 0x21dd51ae0d0002000221dd61ae0e000200022aaaa21dd5000200022aaab21dd60002000235c1b2aaaa0002000235c1b2aaab0002000243baa35c1b00010000 bank1 7
set_option maxRecDepth 12000 in
def p1x61y1Base : Cache p1x61y1BaseCode := fromSum (Eq.refl (1+p1x61y1BaseCode))

def p1x61y1Code := polish 1 61 0 p1x61y1Base.val
set_option maxRecDepth 8000 in
def p1x61y1 : Cache p1x61y1Code := fromSum (Eq.refl (1+p1x61y1Code))

def p1x61y8BaseCode := columnSpan 1 61 8 0x1ae0e1555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y8Base : Cache p1x61y8BaseCode := fromSum (Eq.refl (1+p1x61y8BaseCode))

def p1x61y8Code := polish 1 61 0 p1x61y8Base.val
set_option maxRecDepth 8000 in
def p1x61y8 : Cache p1x61y8Code := fromSum (Eq.refl (1+p1x61y8Code))

def p1x61y9BaseCode := columnSpan 1 61 9 0x1555510eea000200021555610eeb000200021ae0d1555500010000 bank1 3
set_option maxRecDepth 12000 in
def p1x61y9Base : Cache p1x61y9BaseCode := fromSum (Eq.refl (1+p1x61y9BaseCode))

def p1x61y9Code := polish 1 61 0 p1x61y9Base.val
set_option maxRecDepth 8000 in
def p1x61y9 : Cache p1x61y9Code := fromSum (Eq.refl (1+p1x61y9Code))

def p1x61y12BaseCode := columnSpan 1 61 12 0x10eeb0d70700010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y12Base : Cache p1x61y12BaseCode := fromSum (Eq.refl (1+p1x61y12BaseCode))

def p1x61y12Code := polish 1 61 0 p1x61y12Base.val
set_option maxRecDepth 8000 in
def p1x61y12 : Cache p1x61y12Code := fromSum (Eq.refl (1+p1x61y12Code))

def p1x61y13BaseCode := columnSpan 1 61 13 0x10eea0d70600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y13Base : Cache p1x61y13BaseCode := fromSum (Eq.refl (1+p1x61y13BaseCode))

def p1x61y13Code := polish 1 61 0 p1x61y13Base.val
set_option maxRecDepth 8000 in
def p1x61y13 : Cache p1x61y13Code := fromSum (Eq.refl (1+p1x61y13Code))

def p1x61y14BaseCode := columnSpan 1 61 14 0xd7070aaab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y14Base : Cache p1x61y14BaseCode := fromSum (Eq.refl (1+p1x61y14BaseCode))

def p1x61y14Code := polish 1 61 0 p1x61y14Base.val
set_option maxRecDepth 8000 in
def p1x61y14 : Cache p1x61y14Code := fromSum (Eq.refl (1+p1x61y14Code))

def p1x61y15BaseCode := columnSpan 1 61 15 0xaaaa08775000200020aaab08776000200020d7060aaaa00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x61y15Base : Cache p1x61y15BaseCode := fromSum (Eq.refl (1+p1x61y15BaseCode))

def p1x61y15Code := polish 1 61 0 p1x61y15Base.val
set_option maxRecDepth 8000 in
def p1x61y15 : Cache p1x61y15Code := fromSum (Eq.refl (1+p1x61y15Code))

def p1x61y18BaseCode := columnSpan 1 61 18 0x877606b8400020000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y18Base : Cache p1x61y18BaseCode := fromSum (Eq.refl (1+p1x61y18BaseCode))

def p1x61y18Code := polish 1 61 14 p1x61y18Base.val
set_option maxRecDepth 8000 in
def p1x61y18 : Cache p1x61y18Code := fromSum (Eq.refl (1+p1x61y18Code))

def p1x61y19BaseCode := columnSpan 1 61 19 0x6b83055550002000206b8405556000200020877506b8300020000 bank1 3
set_option maxRecDepth 12000 in
def p1x61y19Base : Cache p1x61y19BaseCode := fromSum (Eq.refl (1+p1x61y19BaseCode))

def p1x61y19Code := polish 1 61 14 p1x61y19Base.val
set_option maxRecDepth 8000 in
def p1x61y19 : Cache p1x61y19Code := fromSum (Eq.refl (1+p1x61y19Code))

def p1x61y22BaseCode := columnSpan 1 61 22 0x5556043bb00040001 bank1 1
set_option maxRecDepth 12000 in
def p1x61y22Base : Cache p1x61y22BaseCode := fromSum (Eq.refl (1+p1x61y22BaseCode))

def p1x61y22Code := polish 1 61 14 p1x61y22Base.val
set_option maxRecDepth 8000 in
def p1x61y22 : Cache p1x61y22Code := fromSum (Eq.refl (1+p1x61y22Code))

def p1x61y23BaseCode := columnSpan 1 61 23 0x5555043ba00040001 bank1 1
set_option maxRecDepth 12000 in
def p1x61y23Base : Cache p1x61y23BaseCode := fromSum (Eq.refl (1+p1x61y23BaseCode))

def p1x61y23Code := polish 1 61 14 p1x61y23Base.val
set_option maxRecDepth 8000 in
def p1x61y23 : Cache p1x61y23Code := fromSum (Eq.refl (1+p1x61y23Code))

def p1x61y24BaseCode := columnSpan 1 61 24 0x43bb035c200010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y24Base : Cache p1x61y24BaseCode := fromSum (Eq.refl (1+p1x61y24BaseCode))

def p1x61y24Code := polish 1 61 0 p1x61y24Base.val
set_option maxRecDepth 8000 in
def p1x61y24 : Cache p1x61y24Code := fromSum (Eq.refl (1+p1x61y24Code))

def p1x61y25BaseCode := columnSpan 1 61 25 0x43ba035c100010000 bank1 1
set_option maxRecDepth 12000 in
def p1x61y25Base : Cache p1x61y25BaseCode := fromSum (Eq.refl (1+p1x61y25BaseCode))

def p1x61y25Code := polish 1 61 0 p1x61y25Base.val
set_option maxRecDepth 8000 in
def p1x61y25 : Cache p1x61y25Code := fromSum (Eq.refl (1+p1x61y25Code))

def p1x61y26BaseCode := columnSpan 1 61 26 0x2aab021de00040000035c102aaa00010000035c202aab00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x61y26Base : Cache p1x61y26BaseCode := fromSum (Eq.refl (1+p1x61y26BaseCode))

def p1x61y26Code := polish 1 61 14 p1x61y26Base.val
set_option maxRecDepth 8000 in
def p1x61y26 : Cache p1x61y26Code := fromSum (Eq.refl (1+p1x61y26Code))

def p1x61y29BaseCode := columnSpan 1 61 29 0x21de01ae10004000102aaa021dd00040000 bank1 2
set_option maxRecDepth 12000 in
def p1x61y29Base : Cache p1x61y29BaseCode := fromSum (Eq.refl (1+p1x61y29BaseCode))

def p1x61y29Code := polish 1 61 14 p1x61y29Base.val
set_option maxRecDepth 8000 in
def p1x61y29 : Cache p1x61y29Code := fromSum (Eq.refl (1+p1x61y29Code))

def p1x61y31BaseCode := columnSpan 1 61 31 0x1ae1015550004000101ae10155600040001021dd01ae100040001 bank1 3
set_option maxRecDepth 12000 in
def p1x61y31Base : Cache p1x61y31BaseCode := fromSum (Eq.refl (1+p1x61y31BaseCode))

def p1x61y31Code := polish 1 61 14 p1x61y31Base.val
set_option maxRecDepth 8000 in
def p1x61y31 : Cache p1x61y31Code := fromSum (Eq.refl (1+p1x61y31Code))

def p1x61y34BaseCode := columnSpan 1 61 34 0x10ef00d710008000301555010ee0008000301556010ef00080003 bank1 3
set_option maxRecDepth 12000 in
def p1x61y34Base : Cache p1x61y34BaseCode := fromSum (Eq.refl (1+p1x61y34BaseCode))

def p1x61y34Code := polish 1 61 14 p1x61y34Base.val
set_option maxRecDepth 8000 in
def p1x61y34 : Cache p1x61y34Code := fromSum (Eq.refl (1+p1x61y34Code))

def p1x61y37BaseCode := columnSpan 1 61 37 0xd7000aaa0008000200d7100aab00080002010ee00d7000080003 bank1 3
set_option maxRecDepth 12000 in
def p1x61y37Base : Cache p1x61y37BaseCode := fromSum (Eq.refl (1+p1x61y37BaseCode))

def p1x61y37Code := polish 1 61 14 p1x61y37Base.val
set_option maxRecDepth 8000 in
def p1x61y37 : Cache p1x61y37Code := fromSum (Eq.refl (1+p1x61y37Code))

def p1x61y40BaseCode := columnSpan 1 61 40 0x878006b90010000600aaa008770008000000aab0087800080000 bank1 3
set_option maxRecDepth 12000 in
def p1x61y40Base : Cache p1x61y40BaseCode := fromSum (Eq.refl (1+p1x61y40BaseCode))

def p1x61y40Code := polish 1 61 14 p1x61y40Base.val
set_option maxRecDepth 8000 in
def p1x61y40 : Cache p1x61y40Code := fromSum (Eq.refl (1+p1x61y40Code))

def p1x61y43BaseCode := columnSpan 1 61 43 0x5560043c000f0004006b800555000f0005006b900556000f000500877006b800100006 bank1 4
set_option maxRecDepth 12000 in
def p1x61y43Base : Cache p1x61y43BaseCode := fromSum (Eq.refl (1+p1x61y43BaseCode))

def p1x61y43Code := polish 1 61 14 p1x61y43Base.val
set_option maxRecDepth 8000 in
def p1x61y43 : Cache p1x61y43Code := fromSum (Eq.refl (1+p1x61y43Code))

def p1x61y47BaseCode := columnSpan 1 61 47 0x35c002aa001e000c0035c002ab001e000c0043b0035c001000010043c0035c00100001005550043b000f0004 bank1 5
set_option maxRecDepth 12000 in
def p1x61y47Base : Cache p1x61y47BaseCode := fromSum (Eq.refl (1+p1x61y47BaseCode))

def p1x61y47Code := polish 1 61 14 p1x61y47Base.val
set_option maxRecDepth 8000 in
def p1x61y47 : Cache p1x61y47Code := fromSum (Eq.refl (1+p1x61y47Code))

def p1x61y52BaseCode := columnSpan 1 61 52 0x1ae0015500160000001ae00156001600000021d001ae001e00080021e001ae001e0008002aa0021d001d0008002ab0021e001d0008 bank1 6
set_option maxRecDepth 12000 in
def p1x61y52Base : Cache p1x61y52BaseCode := fromSum (Eq.refl (1+p1x61y52BaseCode))

def p1x61y52Code := polish 1 61 14 p1x61y52Base.val
set_option maxRecDepth 8000 in
def p1x61y52 : Cache p1x61y52Code := fromSum (Eq.refl (1+p1x61y52Code))

def p1x61y58BaseCode := columnSpan 1 61 58 0x870006b005e002e000880006c005e002e000aa000870065003d000ab000880065003d000d7000aa002d0009000d7000ab002d00090010f000d7003100130010f000d700310013001550010f00340017001560010f00340017 bank1 10
set_option maxRecDepth 12000 in
def p1x61y58Base : Cache p1x61y58BaseCode := fromSum (Eq.refl (1+p1x61y58BaseCode))

def p1x61y58Code := polish 1 61 14 p1x61y58Base.val
set_option maxRecDepth 8000 in
def p1x61y58 : Cache p1x61y58Code := fromSum (Eq.refl (1+p1x61y58Code))

def p1x61y68BaseCode := columnSpan 1 61 68 0x136a136a0000100000136a136a00000000001a9d1a9d00001000011a9d1a9d000000000000a400a4000010000100a400a4000000000005ad05ad000010000105ad05ad000000000009ef09ef000010000109ef09ef00000000000d800d8000001000010d800d80000010000000720072000010000100720072000010000102fd02fd000010000102fd02fd000010000105180518000020000105180518000010000106d006d0000020000206d006d0000020000100560056000020000200560056000020000201960196000030000201960196000030000202930293000040000302930293000040000303820382000050000403820382000050000400310031000060000500310031000060000500d700d7000070000600d700d70000800006015b015b0000900007015b015b0000a0000801c201c20000b0000901c201c20000d0000a002200220000e0000b00220022000110000d00740074000110000e00740074000150001100b200b2000160001100b200b20001b00015010e00e50001b00016010e00e5000220001b0064001a000220001b0064001a0002a00022007a00370002b00022007a0037000350002a00a1005f000360002b00a1005f000430003500ae0075000440003600ae007500055000430042000c00056000440042000c0006b00055005200240006c0005600520024 bank1 56
set_option maxRecDepth 12000 in
def p1x61y68Base : Cache p1x61y68BaseCode := fromSum (Eq.refl (1+p1x61y68BaseCode))

def p1x61y68Code := polish 1 61 14 p1x61y68Base.val
set_option maxRecDepth 8000 in
def p1x61y68 : Cache p1x61y68Code := fromSum (Eq.refl (1+p1x61y68Code))

def p1x62y0BaseCode := columnSpan 1 62 0 0x5555643bab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y0Base : Cache p1x62y0BaseCode := fromSum (Eq.refl (1+p1x62y0BaseCode))

def p1x62y0Code := polish 1 62 0 p1x62y0Base.val
set_option maxRecDepth 8000 in
def p1x62y0 : Cache p1x62y0Code := fromSum (Eq.refl (1+p1x62y0Code))

def p1x62y1BaseCode := columnSpan 1 62 1 0x2aaaa21dd5000200022aaab21dd60002000235c1b2aaaa0002000235c1b2aaab0002000243baa35c1b0002000243bab35c1b000200025555543baa00010000 bank1 7
set_option maxRecDepth 12000 in
def p1x62y1Base : Cache p1x62y1BaseCode := fromSum (Eq.refl (1+p1x62y1BaseCode))

def p1x62y1Code := polish 1 62 0 p1x62y1Base.val
set_option maxRecDepth 8000 in
def p1x62y1 : Cache p1x62y1Code := fromSum (Eq.refl (1+p1x62y1Code))

end
end OrderTriple.Witness
