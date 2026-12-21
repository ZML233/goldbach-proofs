import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Market1
/-
SPDX-License-Identifier: Apache-2.0

Products along consecutive diagonals of the exponent grid.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def p1x62y8BaseCode := columnSpan 1 62 8 0x21dd61ae0e00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y8Base : Cache p1x62y8BaseCode := fromSum (Eq.refl (1+p1x62y8BaseCode))

def p1x62y8Code := polish 1 62 0 p1x62y8Base.val
set_option maxRecDepth 8000 in
def p1x62y8 : Cache p1x62y8Code := fromSum (Eq.refl (1+p1x62y8Code))

def p1x62y9BaseCode := columnSpan 1 62 9 0x1ae0d15555000200021ae0e155560002000221dd51ae0d00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x62y9Base : Cache p1x62y9BaseCode := fromSum (Eq.refl (1+p1x62y9BaseCode))

def p1x62y9Code := polish 1 62 0 p1x62y9Base.val
set_option maxRecDepth 8000 in
def p1x62y9 : Cache p1x62y9Code := fromSum (Eq.refl (1+p1x62y9Code))

def p1x62y12BaseCode := columnSpan 1 62 12 0x1555610eeb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y12Base : Cache p1x62y12BaseCode := fromSum (Eq.refl (1+p1x62y12BaseCode))

def p1x62y12Code := polish 1 62 0 p1x62y12Base.val
set_option maxRecDepth 8000 in
def p1x62y12 : Cache p1x62y12Code := fromSum (Eq.refl (1+p1x62y12Code))

def p1x62y13BaseCode := columnSpan 1 62 13 0x1555510eea00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y13Base : Cache p1x62y13BaseCode := fromSum (Eq.refl (1+p1x62y13BaseCode))

def p1x62y13Code := polish 1 62 0 p1x62y13Base.val
set_option maxRecDepth 8000 in
def p1x62y13 : Cache p1x62y13Code := fromSum (Eq.refl (1+p1x62y13Code))

def p1x62y14BaseCode := columnSpan 1 62 14 0x10eeb0d70700010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y14Base : Cache p1x62y14BaseCode := fromSum (Eq.refl (1+p1x62y14BaseCode))

def p1x62y14Code := polish 1 62 0 p1x62y14Base.val
set_option maxRecDepth 8000 in
def p1x62y14 : Cache p1x62y14Code := fromSum (Eq.refl (1+p1x62y14Code))

def p1x62y15BaseCode := columnSpan 1 62 15 0xd7060aaaa000200020d7070aaab0002000210eea0d70600010000 bank1 3
set_option maxRecDepth 12000 in
def p1x62y15Base : Cache p1x62y15BaseCode := fromSum (Eq.refl (1+p1x62y15BaseCode))

def p1x62y15Code := polish 1 62 0 p1x62y15Base.val
set_option maxRecDepth 8000 in
def p1x62y15 : Cache p1x62y15Code := fromSum (Eq.refl (1+p1x62y15Code))

def p1x62y18BaseCode := columnSpan 1 62 18 0xaaab0877600020000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y18Base : Cache p1x62y18BaseCode := fromSum (Eq.refl (1+p1x62y18BaseCode))

def p1x62y18Code := polish 1 62 15 p1x62y18Base.val
set_option maxRecDepth 8000 in
def p1x62y18 : Cache p1x62y18Code := fromSum (Eq.refl (1+p1x62y18Code))

def p1x62y19BaseCode := columnSpan 1 62 19 0xaaaa0877500020000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y19Base : Cache p1x62y19BaseCode := fromSum (Eq.refl (1+p1x62y19BaseCode))

def p1x62y19Code := polish 1 62 15 p1x62y19Base.val
set_option maxRecDepth 8000 in
def p1x62y19 : Cache p1x62y19Code := fromSum (Eq.refl (1+p1x62y19Code))

def p1x62y20BaseCode := columnSpan 1 62 20 0x6b8405556000400010877506b83000200020877606b8400020002 bank1 3
set_option maxRecDepth 12000 in
def p1x62y20Base : Cache p1x62y20BaseCode := fromSum (Eq.refl (1+p1x62y20BaseCode))

def p1x62y20Code := polish 1 62 15 p1x62y20Base.val
set_option maxRecDepth 8000 in
def p1x62y20 : Cache p1x62y20Code := fromSum (Eq.refl (1+p1x62y20Code))

def p1x62y23BaseCode := columnSpan 1 62 23 0x6b830555500040001 bank1 1
set_option maxRecDepth 12000 in
def p1x62y23Base : Cache p1x62y23BaseCode := fromSum (Eq.refl (1+p1x62y23BaseCode))

def p1x62y23Code := polish 1 62 15 p1x62y23Base.val
set_option maxRecDepth 8000 in
def p1x62y23 : Cache p1x62y23Code := fromSum (Eq.refl (1+p1x62y23Code))

def p1x62y24BaseCode := columnSpan 1 62 24 0x5556043bb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y24Base : Cache p1x62y24BaseCode := fromSum (Eq.refl (1+p1x62y24BaseCode))

def p1x62y24Code := polish 1 62 0 p1x62y24Base.val
set_option maxRecDepth 8000 in
def p1x62y24 : Cache p1x62y24Code := fromSum (Eq.refl (1+p1x62y24Code))

def p1x62y25BaseCode := columnSpan 1 62 25 0x5555043ba00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y25Base : Cache p1x62y25BaseCode := fromSum (Eq.refl (1+p1x62y25BaseCode))

def p1x62y25Code := polish 1 62 0 p1x62y25Base.val
set_option maxRecDepth 8000 in
def p1x62y25 : Cache p1x62y25Code := fromSum (Eq.refl (1+p1x62y25Code))

def p1x62y26BaseCode := columnSpan 1 62 26 0x43bb035c200010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y26Base : Cache p1x62y26BaseCode := fromSum (Eq.refl (1+p1x62y26BaseCode))

def p1x62y26Code := polish 1 62 0 p1x62y26Base.val
set_option maxRecDepth 8000 in
def p1x62y26 : Cache p1x62y26Code := fromSum (Eq.refl (1+p1x62y26Code))

def p1x62y27BaseCode := columnSpan 1 62 27 0x43ba035c100010000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y27Base : Cache p1x62y27BaseCode := fromSum (Eq.refl (1+p1x62y27BaseCode))

def p1x62y27Code := polish 1 62 0 p1x62y27Base.val
set_option maxRecDepth 8000 in
def p1x62y27 : Cache p1x62y27Code := fromSum (Eq.refl (1+p1x62y27Code))

def p1x62y28BaseCode := columnSpan 1 62 28 0x35c202aab00040000 bank1 1
set_option maxRecDepth 12000 in
def p1x62y28Base : Cache p1x62y28BaseCode := fromSum (Eq.refl (1+p1x62y28BaseCode))

def p1x62y28Code := polish 1 62 14 p1x62y28Base.val
set_option maxRecDepth 8000 in
def p1x62y28 : Cache p1x62y28Code := fromSum (Eq.refl (1+p1x62y28Code))

def p1x62y29BaseCode := columnSpan 1 62 29 0x2aab021de00030001035c102aaa00040000 bank1 2
set_option maxRecDepth 12000 in
def p1x62y29Base : Cache p1x62y29BaseCode := fromSum (Eq.refl (1+p1x62y29BaseCode))

def p1x62y29Code := polish 1 62 14 p1x62y29Base.val
set_option maxRecDepth 8000 in
def p1x62y29 : Cache p1x62y29Code := fromSum (Eq.refl (1+p1x62y29Code))

def p1x62y31BaseCode := columnSpan 1 62 31 0x21dd01ae100040001021de01ae10004000102aaa021dd00030001 bank1 3
set_option maxRecDepth 12000 in
def p1x62y31Base : Cache p1x62y31BaseCode := fromSum (Eq.refl (1+p1x62y31BaseCode))

def p1x62y31Code := polish 1 62 14 p1x62y31Base.val
set_option maxRecDepth 8000 in
def p1x62y31 : Cache p1x62y31Code := fromSum (Eq.refl (1+p1x62y31Code))

def p1x62y34BaseCode := columnSpan 1 62 34 0x1556010ef0007000301ae1015550007000301ae10155600070003 bank1 3
set_option maxRecDepth 12000 in
def p1x62y34Base : Cache p1x62y34BaseCode := fromSum (Eq.refl (1+p1x62y34BaseCode))

def p1x62y34Code := polish 1 62 14 p1x62y34Base.val
set_option maxRecDepth 8000 in
def p1x62y34 : Cache p1x62y34Code := fromSum (Eq.refl (1+p1x62y34Code))

def p1x62y37BaseCode := columnSpan 1 62 37 0xd7100aab00040000010ee00d7000060002010ef00d710006000201555010ee00070003 bank1 4
set_option maxRecDepth 12000 in
def p1x62y37Base : Cache p1x62y37BaseCode := fromSum (Eq.refl (1+p1x62y37BaseCode))

def p1x62y37Code := polish 1 62 14 p1x62y37Base.val
set_option maxRecDepth 8000 in
def p1x62y37 : Cache p1x62y37Code := fromSum (Eq.refl (1+p1x62y37Code))

def p1x62y41BaseCode := columnSpan 1 62 41 0x6b80055500080004006b9005560008000400877006b80009000500878006b90009000500aaa00877000c000600aab00878000c000600d7000aaa00040000 bank1 7
set_option maxRecDepth 12000 in
def p1x62y41Base : Cache p1x62y41BaseCode := fromSum (Eq.refl (1+p1x62y41BaseCode))

def p1x62y41Code := polish 1 62 14 p1x62y41Base.val
set_option maxRecDepth 8000 in
def p1x62y41 : Cache p1x62y41Code := fromSum (Eq.refl (1+p1x62y41Code))

def p1x62y48BaseCode := columnSpan 1 62 48 0xae40ae400001000000ae40ae40000000000136a136a0000100001136a136a00000000001a9d1a9d00001000011a9d1a9d000000000000a400a4000010000100a400a4000000000005ad05ad000010000105ad05ad000000000009ef09ef000010000109ef09ef00001000000d800d8000001000010d800d80000010000100720072000010000100720072000010000102fd02fd000020000102fd02fd000010000105180518000020000205180518000020000106d006d0000020000206d006d0000020000200560056000030000200560056000030000201960196000040000301960196000040000302930293000050000402930293000050000403820382000060000503820382000060000500310031000070000600310031000080000600d700d7000090000700d700d70000a00008015b015b0000b00009015b015b0000d0000a01c201c20000e0000b01c201c2000110000d00220022000110000e002200220001500011007400740001600011007400740001b0001500b200b20001b0001600b200b2000220001b00e500e5000220001b00e500e50002a00022001a001a0002b00022001a001a000350002a00370037000360002b003700370004300035005f005f0004400036005f005f0005500043007500750005600044007500750006b00055000c000c0006c00056000c000c000870006b00240024000880006c00240024000aa00087002e002e000ab00088002e002e000d7000aa003d003d000d7000ab003d003d0010f000d7000900090010f000d700090009001550010f00130013001560010f00130013001ae0015500170017001ae00156001700170021d001ae000000000021e001ae00000000002aa0021d00080008002ab0021e000800080035c002aa000d00080035c002ab000d00080043b0035c0013000c0043c0035c0013000c005550043b00080001005560043c00080001 bank1 78
set_option maxRecDepth 12000 in
def p1x62y48Base : Cache p1x62y48BaseCode := fromSum (Eq.refl (1+p1x62y48BaseCode))

def p1x62y48Code := polish 1 62 14 p1x62y48Base.val
set_option maxRecDepth 8000 in
def p1x62y48 : Cache p1x62y48Code := fromSum (Eq.refl (1+p1x62y48Code))

def p1x63y0BaseCode := columnSpan 1 63 0 0x6b8375555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y0Base : Cache p1x63y0BaseCode := fromSum (Eq.refl (1+p1x63y0BaseCode))

def p1x63y0Code := polish 1 63 0 p1x63y0Base.val
set_option maxRecDepth 8000 in
def p1x63y0 : Cache p1x63y0Code := fromSum (Eq.refl (1+p1x63y0Code))

def p1x63y1BaseCode := columnSpan 1 63 1 0x35c1b2aaaa0002000235c1b2aaab0002000243baa35c1b0002000243bab35c1b000200025555543baa000200025555643bab000200026b8365555500010000 bank1 7
set_option maxRecDepth 12000 in
def p1x63y1Base : Cache p1x63y1BaseCode := fromSum (Eq.refl (1+p1x63y1BaseCode))

def p1x63y1Code := polish 1 63 0 p1x63y1Base.val
set_option maxRecDepth 8000 in
def p1x63y1 : Cache p1x63y1Code := fromSum (Eq.refl (1+p1x63y1Code))

def p1x63y8BaseCode := columnSpan 1 63 8 0x2aaab21dd600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y8Base : Cache p1x63y8BaseCode := fromSum (Eq.refl (1+p1x63y8BaseCode))

def p1x63y8Code := polish 1 63 0 p1x63y8Base.val
set_option maxRecDepth 8000 in
def p1x63y8 : Cache p1x63y8Code := fromSum (Eq.refl (1+p1x63y8Code))

def p1x63y9BaseCode := columnSpan 1 63 9 0x21dd51ae0d0002000221dd61ae0e000200022aaaa21dd500010000 bank1 3
set_option maxRecDepth 12000 in
def p1x63y9Base : Cache p1x63y9BaseCode := fromSum (Eq.refl (1+p1x63y9BaseCode))

def p1x63y9Code := polish 1 63 0 p1x63y9Base.val
set_option maxRecDepth 8000 in
def p1x63y9 : Cache p1x63y9Code := fromSum (Eq.refl (1+p1x63y9Code))

def p1x63y12BaseCode := columnSpan 1 63 12 0x1ae0e1555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y12Base : Cache p1x63y12BaseCode := fromSum (Eq.refl (1+p1x63y12BaseCode))

def p1x63y12Code := polish 1 63 0 p1x63y12Base.val
set_option maxRecDepth 8000 in
def p1x63y12 : Cache p1x63y12Code := fromSum (Eq.refl (1+p1x63y12Code))

def p1x63y13BaseCode := columnSpan 1 63 13 0x1ae0d1555500010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y13Base : Cache p1x63y13BaseCode := fromSum (Eq.refl (1+p1x63y13BaseCode))

def p1x63y13Code := polish 1 63 0 p1x63y13Base.val
set_option maxRecDepth 8000 in
def p1x63y13 : Cache p1x63y13Code := fromSum (Eq.refl (1+p1x63y13Code))

def p1x63y14BaseCode := columnSpan 1 63 14 0x1555610eeb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y14Base : Cache p1x63y14BaseCode := fromSum (Eq.refl (1+p1x63y14BaseCode))

def p1x63y14Code := polish 1 63 0 p1x63y14Base.val
set_option maxRecDepth 8000 in
def p1x63y14 : Cache p1x63y14Code := fromSum (Eq.refl (1+p1x63y14Code))

def p1x63y15BaseCode := columnSpan 1 63 15 0x10eea0d7060002000210eeb0d707000200021555510eea00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x63y15Base : Cache p1x63y15BaseCode := fromSum (Eq.refl (1+p1x63y15BaseCode))

def p1x63y15Code := polish 1 63 0 p1x63y15Base.val
set_option maxRecDepth 8000 in
def p1x63y15 : Cache p1x63y15Code := fromSum (Eq.refl (1+p1x63y15Code))

def p1x63y18BaseCode := columnSpan 1 63 18 0xd7070aaab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x63y18Base : Cache p1x63y18BaseCode := fromSum (Eq.refl (1+p1x63y18BaseCode))

def p1x63y18Code := polish 1 63 0 p1x63y18Base.val
set_option maxRecDepth 8000 in
def p1x63y18 : Cache p1x63y18Code := fromSum (Eq.refl (1+p1x63y18Code))

def p1x63y19BaseCode := columnSpan 1 63 19 0xaaaa08775000200020aaab08776000200020d7060aaaa00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x63y19Base : Cache p1x63y19BaseCode := fromSum (Eq.refl (1+p1x63y19BaseCode))

def p1x63y19Code := polish 1 63 0 p1x63y19Base.val
set_option maxRecDepth 8000 in
def p1x63y19 : Cache p1x63y19Code := fromSum (Eq.refl (1+p1x63y19Code))

def p1x63y22BaseCode := columnSpan 1 63 22 0x877606b8400020001 bank1 1
set_option maxRecDepth 12000 in
def p1x63y22Base : Cache p1x63y22BaseCode := fromSum (Eq.refl (1+p1x63y22BaseCode))

def p1x63y22Code := polish 1 63 0 p1x63y22Base.val
set_option maxRecDepth 8000 in
def p1x63y22 : Cache p1x63y22Code := fromSum (Eq.refl (1+p1x63y22Code))

def p1x63y23BaseCode := columnSpan 1 63 23 0xce00ce000010000000ce00ce00000000000ae40ae400001000010ae40ae40000000000136a136a0000100001136a136a00000000001a9d1a9d00001000011a9d1a9d000000000000a400a4000010000100a400a4000000000005ad05ad000010000105ad05ad000010000009ef09ef000010000109ef09ef00001000010d800d8000001000010d800d80000010000100720072000020000100720072000010000102fd02fd000020000202fd02fd000020000105180518000020000205180518000020000206d006d0000030000206d006d00000300002005600560000400003005600560000400003019601960000500004019601960000500004029302930000600005029302930000600005038203820000700006038203820000800006003100310000900007003100310000a0000800d700d70000b0000900d700d70000d0000a015b015b0000e0000b015b015b000110000d01c201c2000110000e01c201c20001500011002200220001600011002200220001b00015007400740001b0001600740074000220001b00b200b2000220001b00b200b20002a0002200e500e50002b0002200e500e5000350002a001a001a000360002b001a001a0004300035003700370004400036003700370005500043005f005f0005600044005f005f0006b00055007500750006c0005600750075000870006b000c000c000880006c000c000c000aa0008700240024000ab0008800240024000d7000aa002e002e000d7000ab002e002e0010f000d7003d003d0010f000d7003d003d001550010f00090009001560010f00090009001ae0015500130013001ae00156001300130021d001ae001700170021e001ae00170017002aa0021d00000000002ab0021e000000000035c002aa000800080035c002ab000800080043b0035c000800080043c0035c00080008005550043b000c000c005560043c000c000c006b80055500010001006b9005560001000100877006b80004000400878006b90004000400aaa008770005000500aab008780005000500d7000aaa0006000600d7100aab00060006010ee00d7000000000010ef00d710000000001555010ee0002000201556010ef0002000201ae1015550003000301ae10155600030003021dd01ae100030003021de01ae10003000302aaa021dd0001000102aab021de00010001035c102aaa00010001035c202aab00010001043ba035c100000000043bb035c20000000005555043ba0000000005556043bb0000000006b83055550000000006b8405556000000000877506b8300020001 bank1 105
set_option maxRecDepth 12000 in
def p1x63y23Base : Cache p1x63y23BaseCode := fromSum (Eq.refl (1+p1x63y23BaseCode))

def p1x63y23Code := polish 1 63 0 p1x63y23Base.val
set_option maxRecDepth 8000 in
def p1x63y23 : Cache p1x63y23Code := fromSum (Eq.refl (1+p1x63y23Code))

def p1x64y0BaseCode := columnSpan 1 64 0 0x349c349c0000100000349c349c000000000000ce00ce000010000100ce00ce00000000000ae40ae400001000010ae40ae40000000000136a136a0000100001136a136a00000000001a9d1a9d00001000011a9d1a9d000000000000a400a4000010000100a400a4000010000005ad05ad000010000105ad05ad000010000109ef09ef000010000109ef09ef00001000010d800d8000002000010d800d80000010000100720072000020000200720072000020000102fd02fd000020000202fd02fd000020000205180518000030000205180518000030000206d006d0000040000306d006d00000400003005600560000500004005600560000500004019601960000600005019601960000600005029302930000700006029302930000800006038203820000900007038203820000a00008003100310000b00009003100310000d0000a00d700d70000e0000b00d700d7000110000d015b015b000110000e015b015b000150001101c201c2000160001101c201c20001b00015002200220001b0001600220022000220001b00740074000220001b007400740002a0002200b200b20002b0002200b200b2000350002a00e500e5000360002b00e500e50004300035001a001a0004400036001a001a0005500043003700370005600044003700370006b00055005f005f0006c00056005f005f000870006b00750075000880006c00750075000aa00087000c000c000ab00088000c000c000d7000aa00240024000d7000ab002400240010f000d7002e002e0010f000d7002e002e001550010f003d003d001560010f003d003d001ae0015500090009001ae00156000900090021d001ae001300130021e001ae00130013002aa0021d00170017002ab0021e001700170035c002aa000000000035c002ab000000000043b0035c000800080043c0035c00080008005550043b00080008005560043c00080008006b800555000c000c006b900556000c000c00877006b80001000100878006b90001000100aaa008770004000400aab008780004000400d7000aaa0005000500d7100aab00050005010ee00d7000060006010ef00d710006000601555010ee0000000001556010ef0000000001ae1015550002000201ae10155600020002021dd01ae100030003021de01ae10003000302aaa021dd0003000302aab021de00030003035c102aaa00010001035c202aab00010001043ba035c100010001043bb035c20001000105555043ba0000000005556043bb0000000006b83055550000000006b8405556000000000877506b83000000000877606b84000000000aaaa08775000100010aaab08776000100010d7060aaaa000200020d7070aaab0002000210eea0d7060000000010eeb0d707000000001555510eea000200021555610eeb000200021ae0d15555000000001ae0e155560000000021dd51ae0d0000000021dd61ae0e000000002aaaa21dd5000200022aaab21dd60002000235c1b2aaaa0000000035c1b2aaab0000000043baa35c1b0002000243bab35c1b000200025555543baa000200025555643bab000200026b83655555000200026b8375555600020002877556b83600000000877556b83700000000 bank1 130
set_option maxRecDepth 12000 in
def p1x64y0Base : Cache p1x64y0BaseCode := fromSum (Eq.refl (1+p1x64y0BaseCode))

def p1x64y0Code := polish 1 64 0 p1x64y0Base.val
set_option maxRecDepth 8000 in
def p1x64y0 : Cache p1x64y0Code := fromSum (Eq.refl (1+p1x64y0Code))

end
end OrderTriple.Witness
