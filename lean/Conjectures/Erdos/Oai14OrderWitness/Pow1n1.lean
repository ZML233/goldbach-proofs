import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Market1
/-
SPDX-License-Identifier: Apache-2.0

Products along consecutive diagonals of the exponent grid.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def p1x55y23BaseCode := columnSpan 1 55 23 0x6b80055500040001006b9005560004000100877006b80004000100878006b90004000100aaa008770004000000aab008780004000000d7000aaa0001000000d7100aab00010000010ee00d7000010000010ef00d710001000001555010ee00040001 bank1 11
set_option maxRecDepth 12000 in
def p1x55y23Base : Cache p1x55y23BaseCode := fromSum (Eq.refl (1+p1x55y23BaseCode))

def p1x55y23Code := polish 1 55 14 p1x55y23Base.val
set_option maxRecDepth 8000 in
def p1x55y23 : Cache p1x55y23Code := fromSum (Eq.refl (1+p1x55y23Code))

def p1x55y34BaseCode := columnSpan 1 55 34 0x10f000d700100001001550010f00100004001560010f00100004001ae0015500100005001ae00156001000050021d001ae001000060021e001ae00100006002aa0021d00080000002ab0021e000800000035c002aa000800020035c002ab000800020043b0035c000800030043c0035c00080003005550043b00080003005560043c00080003 bank1 15
set_option maxRecDepth 12000 in
def p1x55y34Base : Cache p1x55y34BaseCode := fromSum (Eq.refl (1+p1x55y34BaseCode))

def p1x55y34Code := polish 1 55 14 p1x55y34Base.val
set_option maxRecDepth 8000 in
def p1x55y34 : Cache p1x55y34Code := fromSum (Eq.refl (1+p1x55y34Code))

def p1x55y49BaseCode := columnSpan 1 55 49 0x110000d01000075000110000e0100007500015000110080000c00016000110080000c0001b00015008000240001b0001600800024000220001b0080002e000220001b0080002e0002a000220080003d0002b000220080003d000350002a00400009000360002b004000090004300035004000130004400036004000130005500043004000170005600044004000170006b00055002000000006c0005600200000000870006b00200008000880006c00200008000aa0008700200008000ab0008800200008000d7000aa0020000c000d7000ab0020000c0010f000d700100001 bank1 25
set_option maxRecDepth 12000 in
def p1x55y49Base : Cache p1x55y49BaseCode := fromSum (Eq.refl (1+p1x55y49BaseCode))

def p1x55y49Code := polish 1 55 14 p1x55y49Base.val
set_option maxRecDepth 8000 in
def p1x55y49 : Cache p1x55y49Code := fromSum (Eq.refl (1+p1x55y49Code))

def p1x55y74BaseCode := columnSpan 1 55 74 0x100000720000100000100000720000000000100002fd0000100001100002fd0000000000100005180000100001100005180000000000100006d00000100001100006d00000000000080000560000100001080000560000000000080001960000100001080001960000100000080002930000100001080002930000100001080003820000100001080003820000100001040000310000200001040000310000100001040000d70000200002040000d700002000010400015b00002000020400015b0000200002040001c20000300002040001c20000300002020000220000400003020000220000400003020000740000500004020000740000500004020000b20000600005020000b20000600005020000e50000700006020000e500008000060100001a00009000070100001a0000a00008010000370000b00009010000370000d0000a0100005f0000e0000b0100005f bank1 38
set_option maxRecDepth 12000 in
def p1x55y74Base : Cache p1x55y74BaseCode := fromSum (Eq.refl (1+p1x55y74BaseCode))

def p1x55y74Code := polish 1 55 14 p1x55y74Base.val
set_option maxRecDepth 8000 in
def p1x55y74 : Cache p1x55y74Code := fromSum (Eq.refl (1+p1x55y74Code))

def p1x56y0BaseCode := columnSpan 1 56 0 0x1555610eeb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x56y0Base : Cache p1x56y0BaseCode := fromSum (Eq.refl (1+p1x56y0BaseCode))

def p1x56y0Code := polish 1 56 0 p1x56y0Base.val
set_option maxRecDepth 8000 in
def p1x56y0 : Cache p1x56y0Code := fromSum (Eq.refl (1+p1x56y0Code))

def p1x56y1BaseCode := columnSpan 1 56 1 0xaaaa08775000200020aaab08776000200020d7060aaaa000200020d7070aaab0002000210eea0d7060002000210eeb0d707000200021555510eea00010000 bank1 7
set_option maxRecDepth 12000 in
def p1x56y1Base : Cache p1x56y1BaseCode := fromSum (Eq.refl (1+p1x56y1BaseCode))

def p1x56y1Code := polish 1 56 0 p1x56y1Base.val
set_option maxRecDepth 8000 in
def p1x56y1 : Cache p1x56y1Code := fromSum (Eq.refl (1+p1x56y1Code))

def p1x56y8BaseCode := columnSpan 1 56 8 0x877606b8400010000 bank1 1
set_option maxRecDepth 12000 in
def p1x56y8Base : Cache p1x56y8BaseCode := fromSum (Eq.refl (1+p1x56y8BaseCode))

def p1x56y8Code := polish 1 56 0 p1x56y8Base.val
set_option maxRecDepth 8000 in
def p1x56y8 : Cache p1x56y8Code := fromSum (Eq.refl (1+p1x56y8Code))

def p1x56y9BaseCode := columnSpan 1 56 9 0x6b83055550002000206b8405556000200020877506b8300010000 bank1 3
set_option maxRecDepth 12000 in
def p1x56y9Base : Cache p1x56y9BaseCode := fromSum (Eq.refl (1+p1x56y9BaseCode))

def p1x56y9Code := polish 1 56 0 p1x56y9Base.val
set_option maxRecDepth 8000 in
def p1x56y9 : Cache p1x56y9Code := fromSum (Eq.refl (1+p1x56y9Code))

def p1x56y12BaseCode := columnSpan 1 56 12 0x5556043bb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x56y12Base : Cache p1x56y12BaseCode := fromSum (Eq.refl (1+p1x56y12BaseCode))

def p1x56y12Code := polish 1 56 0 p1x56y12Base.val
set_option maxRecDepth 8000 in
def p1x56y12 : Cache p1x56y12Code := fromSum (Eq.refl (1+p1x56y12Code))

def p1x56y13BaseCode := columnSpan 1 56 13 0x5555043ba00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x56y13Base : Cache p1x56y13BaseCode := fromSum (Eq.refl (1+p1x56y13BaseCode))

def p1x56y13Code := polish 1 56 0 p1x56y13Base.val
set_option maxRecDepth 8000 in
def p1x56y13 : Cache p1x56y13Code := fromSum (Eq.refl (1+p1x56y13Code))

def p1x56y14BaseCode := columnSpan 1 56 14 0x43bb035c200010000 bank1 1
set_option maxRecDepth 12000 in
def p1x56y14Base : Cache p1x56y14BaseCode := fromSum (Eq.refl (1+p1x56y14BaseCode))

def p1x56y14Code := polish 1 56 0 p1x56y14Base.val
set_option maxRecDepth 8000 in
def p1x56y14 : Cache p1x56y14Code := fromSum (Eq.refl (1+p1x56y14Code))

def p1x56y15BaseCode := columnSpan 1 56 15 0x35c102aaa00020002035c202aab00020002043ba035c100010000 bank1 3
set_option maxRecDepth 12000 in
def p1x56y15Base : Cache p1x56y15BaseCode := fromSum (Eq.refl (1+p1x56y15BaseCode))

def p1x56y15Code := polish 1 56 0 p1x56y15Base.val
set_option maxRecDepth 8000 in
def p1x56y15 : Cache p1x56y15Code := fromSum (Eq.refl (1+p1x56y15Code))

def p1x56y18BaseCode := columnSpan 1 56 18 0x1ae10155600040001021dd01ae100020002021de01ae10002000202aaa021dd0002000002aab021de00020000 bank1 5
set_option maxRecDepth 12000 in
def p1x56y18Base : Cache p1x56y18BaseCode := fromSum (Eq.refl (1+p1x56y18BaseCode))

def p1x56y18Code := polish 1 56 14 p1x56y18Base.val
set_option maxRecDepth 8000 in
def p1x56y18 : Cache p1x56y18Code := fromSum (Eq.refl (1+p1x56y18Code))

def p1x56y23BaseCode := columnSpan 1 56 23 0xaab008780004000100d7000aaa0004000000d7100aab00040000010ee00d7000010000010ef00d710001000001555010ee0001000001556010ef0001000001ae10155500040001 bank1 8
set_option maxRecDepth 12000 in
def p1x56y23Base : Cache p1x56y23BaseCode := fromSum (Eq.refl (1+p1x56y23BaseCode))

def p1x56y23Code := polish 1 56 14 p1x56y23Base.val
set_option maxRecDepth 8000 in
def p1x56y23 : Cache p1x56y23Code := fromSum (Eq.refl (1+p1x56y23Code))

def p1x56y31BaseCode := columnSpan 1 56 31 0x35c002aa000800000035c002ab000800000043b0035c000800020043c0035c00080002005550043b00080003005560043c00080003006b80055500080003006b9005560008000300877006b80004000100878006b90004000100aaa0087700040001 bank1 11
set_option maxRecDepth 12000 in
def p1x56y31Base : Cache p1x56y31BaseCode := fromSum (Eq.refl (1+p1x56y31BaseCode))

def p1x56y31Code := polish 1 56 14 p1x56y31Base.val
set_option maxRecDepth 8000 in
def p1x56y31 : Cache p1x56y31Code := fromSum (Eq.refl (1+p1x56y31Code))

def p1x56y42BaseCode := columnSpan 1 56 42 0xaa0008700200008000ab0008800200008000d7000aa00200008000d7000ab002000080010f000d70020000c0010f000d70020000c001550010f00100001001560010f00100001001ae0015500100004001ae00156001000040021d001ae001000050021e001ae00100005002aa0021d00100006002ab0021e00100006 bank1 14
set_option maxRecDepth 12000 in
def p1x56y42Base : Cache p1x56y42BaseCode := fromSum (Eq.refl (1+p1x56y42BaseCode))

def p1x56y42Code := polish 1 56 14 p1x56y42Base.val
set_option maxRecDepth 8000 in
def p1x56y42 : Cache p1x56y42Code := fromSum (Eq.refl (1+p1x56y42Code))

def p1x56y56BaseCode := columnSpan 1 56 56 0xb000090100001a0000d0000a010000370000e0000b01000037000110000d0100005f000110000e0100005f0001500011010000750001600011010000750001b000150080000c0001b000160080000c000220001b00800024000220001b008000240002a000220080002e0002b000220080002e000350002a0080003d000360002b0080003d0004300035004000090004400036004000090005500043004000130005600044004000130006b00055004000170006c0005600400017000870006b00200000000880006c00200000 bank1 23
set_option maxRecDepth 12000 in
def p1x56y56Base : Cache p1x56y56BaseCode := fromSum (Eq.refl (1+p1x56y56BaseCode))

def p1x56y56Code := polish 1 56 14 p1x56y56Base.val
set_option maxRecDepth 8000 in
def p1x56y56 : Cache p1x56y56Code := fromSum (Eq.refl (1+p1x56y56Code))

def p1x56y79BaseCode := columnSpan 1 56 79 0x1ffe0d8000001000001ffe0d8000000000000ffe007200001000010ffe00720000000000100002fd0000100001100002fd00000000000fff051800001000010fff051800000000000fff06d000001000010fff06d00000000000080000560000100001080000560000100000080001960000100001080001960000100001080002930000100001080002930000100001080003820000200001080003820000100001040000310000200002040000310000200001040000d70000200002040000d700002000020400015b00003000020400015b0000300002040001c20000400003040001c20000400003020000220000500004020000220000500004020000740000600005020000740000600005020000b20000700006020000b20000800006020000e50000900007020000e50000a000080100001a bank1 35
set_option maxRecDepth 12000 in
def p1x56y79Base : Cache p1x56y79BaseCode := fromSum (Eq.refl (1+p1x56y79BaseCode))

def p1x56y79Code := polish 1 56 14 p1x56y79Base.val
set_option maxRecDepth 8000 in
def p1x56y79 : Cache p1x56y79Code := fromSum (Eq.refl (1+p1x56y79Code))

def p1x57y0BaseCode := columnSpan 1 57 0 0x1ae0e1555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x57y0Base : Cache p1x57y0BaseCode := fromSum (Eq.refl (1+p1x57y0BaseCode))

def p1x57y0Code := polish 1 57 0 p1x57y0Base.val
set_option maxRecDepth 8000 in
def p1x57y0 : Cache p1x57y0Code := fromSum (Eq.refl (1+p1x57y0Code))

def p1x57y1BaseCode := columnSpan 1 57 1 0xd7060aaaa000200020d7070aaab0002000210eea0d7060002000210eeb0d707000200021555510eea000200021555610eeb000200021ae0d1555500010000 bank1 7
set_option maxRecDepth 12000 in
def p1x57y1Base : Cache p1x57y1BaseCode := fromSum (Eq.refl (1+p1x57y1BaseCode))

def p1x57y1Code := polish 1 57 0 p1x57y1Base.val
set_option maxRecDepth 8000 in
def p1x57y1 : Cache p1x57y1Code := fromSum (Eq.refl (1+p1x57y1Code))

def p1x57y8BaseCode := columnSpan 1 57 8 0xaaab0877600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x57y8Base : Cache p1x57y8BaseCode := fromSum (Eq.refl (1+p1x57y8BaseCode))

def p1x57y8Code := polish 1 57 0 p1x57y8Base.val
set_option maxRecDepth 8000 in
def p1x57y8 : Cache p1x57y8Code := fromSum (Eq.refl (1+p1x57y8Code))

def p1x57y9BaseCode := columnSpan 1 57 9 0x877506b83000200020877606b84000200020aaaa0877500010000 bank1 3
set_option maxRecDepth 12000 in
def p1x57y9Base : Cache p1x57y9BaseCode := fromSum (Eq.refl (1+p1x57y9BaseCode))

def p1x57y9Code := polish 1 57 0 p1x57y9Base.val
set_option maxRecDepth 8000 in
def p1x57y9 : Cache p1x57y9Code := fromSum (Eq.refl (1+p1x57y9Code))

def p1x57y12BaseCode := columnSpan 1 57 12 0x6b840555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x57y12Base : Cache p1x57y12BaseCode := fromSum (Eq.refl (1+p1x57y12BaseCode))

def p1x57y12Code := polish 1 57 0 p1x57y12Base.val
set_option maxRecDepth 8000 in
def p1x57y12 : Cache p1x57y12Code := fromSum (Eq.refl (1+p1x57y12Code))

def p1x57y13BaseCode := columnSpan 1 57 13 0x6b830555500010000 bank1 1
set_option maxRecDepth 12000 in
def p1x57y13Base : Cache p1x57y13BaseCode := fromSum (Eq.refl (1+p1x57y13BaseCode))

def p1x57y13Code := polish 1 57 0 p1x57y13Base.val
set_option maxRecDepth 8000 in
def p1x57y13 : Cache p1x57y13Code := fromSum (Eq.refl (1+p1x57y13Code))

def p1x57y14BaseCode := columnSpan 1 57 14 0x5556043bb00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x57y14Base : Cache p1x57y14BaseCode := fromSum (Eq.refl (1+p1x57y14BaseCode))

def p1x57y14Code := polish 1 57 0 p1x57y14Base.val
set_option maxRecDepth 8000 in
def p1x57y14 : Cache p1x57y14Code := fromSum (Eq.refl (1+p1x57y14Code))

def p1x57y15BaseCode := columnSpan 1 57 15 0x43ba035c100020002043bb035c20002000205555043ba00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x57y15Base : Cache p1x57y15BaseCode := fromSum (Eq.refl (1+p1x57y15BaseCode))

def p1x57y15Code := polish 1 57 0 p1x57y15Base.val
set_option maxRecDepth 8000 in
def p1x57y15 : Cache p1x57y15Code := fromSum (Eq.refl (1+p1x57y15Code))

def p1x57y18BaseCode := columnSpan 1 57 18 0x2aaa021dd0002000202aab021de00020002035c102aaa00020000035c202aab00020000 bank1 4
set_option maxRecDepth 12000 in
def p1x57y18Base : Cache p1x57y18BaseCode := fromSum (Eq.refl (1+p1x57y18BaseCode))

def p1x57y18Code := polish 1 57 14 p1x57y18Base.val
set_option maxRecDepth 8000 in
def p1x57y18 : Cache p1x57y18Code := fromSum (Eq.refl (1+p1x57y18Code))

def p1x57y22BaseCode := columnSpan 1 57 22 0x1555010ee0001000001556010ef0001000001ae1015550001000001ae10155600010000021dd01ae100040001021de01ae100040001 bank1 6
set_option maxRecDepth 12000 in
def p1x57y22Base : Cache p1x57y22BaseCode := fromSum (Eq.refl (1+p1x57y22BaseCode))

def p1x57y22Code := polish 1 57 14 p1x57y22Base.val
set_option maxRecDepth 8000 in
def p1x57y22 : Cache p1x57y22Code := fromSum (Eq.refl (1+p1x57y22Code))

def p1x57y28BaseCode := columnSpan 1 57 28 0xaaa008770004000100aab008780004000100d7000aaa0004000100d7100aab00040001010ee00d7000040000010ef00d7100040000 bank1 6
set_option maxRecDepth 12000 in
def p1x57y28Base : Cache p1x57y28BaseCode := fromSum (Eq.refl (1+p1x57y28BaseCode))

def p1x57y28Code := polish 1 57 14 p1x57y28Base.val
set_option maxRecDepth 8000 in
def p1x57y28 : Cache p1x57y28Code := fromSum (Eq.refl (1+p1x57y28Code))

def p1x57y34BaseCode := columnSpan 1 57 34 0x43b0035c000800000043c0035c00080000005550043b00080002005560043c00080002006b80055500080003006b9005560008000300877006b80008000300878006b900080003 bank1 8
set_option maxRecDepth 12000 in
def p1x57y34Base : Cache p1x57y34BaseCode := fromSum (Eq.refl (1+p1x57y34BaseCode))

def p1x57y34Code := polish 1 57 14 p1x57y34Base.val
set_option maxRecDepth 8000 in
def p1x57y34 : Cache p1x57y34Code := fromSum (Eq.refl (1+p1x57y34Code))

def p1x57y42BaseCode := columnSpan 1 57 42 0x10f000d700200008001550010f0020000c001560010f0020000c001ae0015500100001001ae00156001000010021d001ae001000040021e001ae00100004002aa0021d00100005002ab0021e001000050035c002aa001000060035c002ab00100006 bank1 11
set_option maxRecDepth 12000 in
def p1x57y42Base : Cache p1x57y42BaseCode := fromSum (Eq.refl (1+p1x57y42BaseCode))

def p1x57y42Code := polish 1 57 14 p1x57y42Base.val
set_option maxRecDepth 8000 in
def p1x57y42 : Cache p1x57y42Code := fromSum (Eq.refl (1+p1x57y42Code))

def p1x57y53BaseCode := columnSpan 1 57 53 0x350002a0080002e000360002b0080002e00043000350080003d00044000360080003d0005500043004000090005600044004000090006b00055004000130006c0005600400013000870006b00400017000880006c00400017000aa0008700200000000ab0008800200000000d7000aa00200008000d7000ab002000080010f000d700200008 bank1 15
set_option maxRecDepth 12000 in
def p1x57y53Base : Cache p1x57y53BaseCode := fromSum (Eq.refl (1+p1x57y53BaseCode))

def p1x57y53Code := polish 1 57 14 p1x57y53Base.val
set_option maxRecDepth 8000 in
def p1x57y53 : Cache p1x57y53Code := fromSum (Eq.refl (1+p1x57y53Code))

def p1x57y68BaseCode := columnSpan 1 57 68 0x30000203ff015b000040000303ff015b0000400003040001c20000500004040001c20000500004020000220000600005020000220000600005020000740000700006020000740000800006020000b20000900007020000b20000a00008020000e50000b00009020000e50000d0000a0100001a0000e0000b0100001a000110000d01000037000110000e0100003700015000110100005f00016000110100005f0001b00015010000750001b0001601000075000220001b0080000c000220001b0080000c0002a00022008000240002b0002200800024 bank1 24
set_option maxRecDepth 12000 in
def p1x57y68Base : Cache p1x57y68BaseCode := fromSum (Eq.refl (1+p1x57y68BaseCode))

def p1x57y68Code := polish 1 57 14 p1x57y68Base.val
set_option maxRecDepth 8000 in
def p1x57y68 : Cache p1x57y68Code := fromSum (Eq.refl (1+p1x57y68Code))

def p1x57y92BaseCode := columnSpan 1 57 92 0x1fdf09ef00001000001fdf09ef00000000001fe90d8000001000011fe90d8000000000000fef007200001000010fef007200000000000ff802fd00001000010ff802fd00000000000ff9051800001000010ff9051800000000000ffa06d000001000010ffa06d0000010000007ff0056000010000107ff0056000010000107fe0196000010000107fe0196000010000107fe0293000020000107fe0293000010000108000382000020000208000382000020000103ff0031000020000203ff00310000200002040000d70000300002040000d7 bank1 24
set_option maxRecDepth 12000 in
def p1x57y92Base : Cache p1x57y92BaseCode := fromSum (Eq.refl (1+p1x57y92BaseCode))

def p1x57y92Code := polish 1 57 14 p1x57y92Base.val
set_option maxRecDepth 8000 in
def p1x57y92 : Cache p1x57y92Code := fromSum (Eq.refl (1+p1x57y92Code))

def p1x58y0BaseCode := columnSpan 1 58 0 0x21dd61ae0e00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x58y0Base : Cache p1x58y0BaseCode := fromSum (Eq.refl (1+p1x58y0BaseCode))

def p1x58y0Code := polish 1 58 0 p1x58y0Base.val
set_option maxRecDepth 8000 in
def p1x58y0 : Cache p1x58y0Code := fromSum (Eq.refl (1+p1x58y0Code))

def p1x58y1BaseCode := columnSpan 1 58 1 0x10eea0d7060002000210eeb0d707000200021555510eea000200021555610eeb000200021ae0d15555000200021ae0e155560002000221dd51ae0d00010000 bank1 7
set_option maxRecDepth 12000 in
def p1x58y1Base : Cache p1x58y1BaseCode := fromSum (Eq.refl (1+p1x58y1BaseCode))

def p1x58y1Code := polish 1 58 0 p1x58y1Base.val
set_option maxRecDepth 8000 in
def p1x58y1 : Cache p1x58y1Code := fromSum (Eq.refl (1+p1x58y1Code))

def p1x58y8BaseCode := columnSpan 1 58 8 0xd7070aaab00010000 bank1 1
set_option maxRecDepth 12000 in
def p1x58y8Base : Cache p1x58y8BaseCode := fromSum (Eq.refl (1+p1x58y8BaseCode))

def p1x58y8Code := polish 1 58 0 p1x58y8Base.val
set_option maxRecDepth 8000 in
def p1x58y8 : Cache p1x58y8Code := fromSum (Eq.refl (1+p1x58y8Code))

def p1x58y9BaseCode := columnSpan 1 58 9 0xaaaa08775000200020aaab08776000200020d7060aaaa00010000 bank1 3
set_option maxRecDepth 12000 in
def p1x58y9Base : Cache p1x58y9BaseCode := fromSum (Eq.refl (1+p1x58y9BaseCode))

def p1x58y9Code := polish 1 58 0 p1x58y9Base.val
set_option maxRecDepth 8000 in
def p1x58y9 : Cache p1x58y9Code := fromSum (Eq.refl (1+p1x58y9Code))

def p1x58y12BaseCode := columnSpan 1 58 12 0x877606b8400010000 bank1 1
set_option maxRecDepth 12000 in
def p1x58y12Base : Cache p1x58y12BaseCode := fromSum (Eq.refl (1+p1x58y12BaseCode))

def p1x58y12Code := polish 1 58 0 p1x58y12Base.val
set_option maxRecDepth 8000 in
def p1x58y12 : Cache p1x58y12Code := fromSum (Eq.refl (1+p1x58y12Code))

def p1x58y13BaseCode := columnSpan 1 58 13 0x877506b8300010000 bank1 1
set_option maxRecDepth 12000 in
def p1x58y13Base : Cache p1x58y13BaseCode := fromSum (Eq.refl (1+p1x58y13BaseCode))

def p1x58y13Code := polish 1 58 0 p1x58y13Base.val
set_option maxRecDepth 8000 in
def p1x58y13 : Cache p1x58y13Code := fromSum (Eq.refl (1+p1x58y13Code))

def p1x58y14BaseCode := columnSpan 1 58 14 0x6b840555600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x58y14Base : Cache p1x58y14BaseCode := fromSum (Eq.refl (1+p1x58y14BaseCode))

def p1x58y14Code := polish 1 58 0 p1x58y14Base.val
set_option maxRecDepth 8000 in
def p1x58y14 : Cache p1x58y14Code := fromSum (Eq.refl (1+p1x58y14Code))

def p1x58y15BaseCode := columnSpan 1 58 15 0x5555043ba0002000205556043bb0002000206b830555500010000 bank1 3
set_option maxRecDepth 12000 in
def p1x58y15Base : Cache p1x58y15BaseCode := fromSum (Eq.refl (1+p1x58y15BaseCode))

def p1x58y15Code := polish 1 58 0 p1x58y15Base.val
set_option maxRecDepth 8000 in
def p1x58y15 : Cache p1x58y15Code := fromSum (Eq.refl (1+p1x58y15Code))

def p1x58y18BaseCode := columnSpan 1 58 18 0x35c102aaa00020002035c202aab00020002043ba035c100020000043bb035c200020000 bank1 4
set_option maxRecDepth 12000 in
def p1x58y18Base : Cache p1x58y18BaseCode := fromSum (Eq.refl (1+p1x58y18BaseCode))

def p1x58y18Code := polish 1 58 14 p1x58y18Base.val
set_option maxRecDepth 8000 in
def p1x58y18 : Cache p1x58y18Code := fromSum (Eq.refl (1+p1x58y18Code))

def p1x58y22BaseCode := columnSpan 1 58 22 0x21de01ae10001000002aaa021dd0004000102aab021de00040001 bank1 3
set_option maxRecDepth 12000 in
def p1x58y22Base : Cache p1x58y22BaseCode := fromSum (Eq.refl (1+p1x58y22BaseCode))

def p1x58y22Code := polish 1 58 14 p1x58y22Base.val
set_option maxRecDepth 8000 in
def p1x58y22 : Cache p1x58y22Code := fromSum (Eq.refl (1+p1x58y22Code))

def p1x58y25BaseCode := columnSpan 1 58 25 0x10ef00d710004000101555010ee0004000001556010ef0004000001ae1015550001000001ae10155600010000021dd01ae100010000 bank1 6
set_option maxRecDepth 12000 in
def p1x58y25Base : Cache p1x58y25BaseCode := fromSum (Eq.refl (1+p1x58y25BaseCode))

def p1x58y25Code := polish 1 58 14 p1x58y25Base.val
set_option maxRecDepth 8000 in
def p1x58y25 : Cache p1x58y25Code := fromSum (Eq.refl (1+p1x58y25Code))

def p1x58y31BaseCode := columnSpan 1 58 31 0x878006b90008000300aaa008770008000300aab008780008000300d7000aaa0004000100d7100aab00040001010ee00d7000040001 bank1 6
set_option maxRecDepth 12000 in
def p1x58y31Base : Cache p1x58y31BaseCode := fromSum (Eq.refl (1+p1x58y31BaseCode))

def p1x58y31Code := polish 1 58 14 p1x58y31Base.val
set_option maxRecDepth 8000 in
def p1x58y31 : Cache p1x58y31Code := fromSum (Eq.refl (1+p1x58y31Code))

def p1x58y37BaseCode := columnSpan 1 58 37 0x43b0035c001000060043c0035c00100006005550043b00080000005560043c00080000006b80055500080002006b9005560008000200877006b800080003 bank1 7
set_option maxRecDepth 12000 in
def p1x58y37Base : Cache p1x58y37BaseCode := fromSum (Eq.refl (1+p1x58y37BaseCode))

def p1x58y37Code := polish 1 58 14 p1x58y37Base.val
set_option maxRecDepth 8000 in
def p1x58y37 : Cache p1x58y37Code := fromSum (Eq.refl (1+p1x58y37Code))

def p1x58y44BaseCode := columnSpan 1 58 44 0x1560010f00200008001ae001550020000c001ae001560020000c0021d001ae001000010021e001ae00100001002aa0021d00100004002ab0021e001000040035c002aa001000050035c002ab00100005 bank1 9
set_option maxRecDepth 12000 in
def p1x58y44Base : Cache p1x58y44BaseCode := fromSum (Eq.refl (1+p1x58y44BaseCode))

def p1x58y44Code := polish 1 58 14 p1x58y44Base.val
set_option maxRecDepth 8000 in
def p1x58y44 : Cache p1x58y44Code := fromSum (Eq.refl (1+p1x58y44Code))

def p1x58y53BaseCode := columnSpan 1 58 53 0x56000440080003d0006b00055004000090006c0005600400009000870006b00400013000880006c00400013000aa0008700400017000ab0008800400017000d7000aa00200000000d7000ab002000000010f000d7002000080010f000d700200008001550010f00200008 bank1 12
set_option maxRecDepth 12000 in
def p1x58y53Base : Cache p1x58y53BaseCode := fromSum (Eq.refl (1+p1x58y53BaseCode))

def p1x58y53Code := polish 1 58 14 p1x58y53Base.val
set_option maxRecDepth 8000 in
def p1x58y53 : Cache p1x58y53Code := fromSum (Eq.refl (1+p1x58y53Code))

def p1x58y65BaseCode := columnSpan 1 58 65 0xd0000a020000e50000e0000b020000e5000110000d00ff001a000110000e00ff001a0001500011010000370001600011010000370001b000150100005f0001b000160100005f000220001b01000075000220001b010000750002a000220080000c0002b000220080000c000350002a00800024000360002b0080002400043000350080002e00044000360080002e00055000430080003d bank1 17
set_option maxRecDepth 12000 in
def p1x58y65Base : Cache p1x58y65BaseCode := fromSum (Eq.refl (1+p1x58y65BaseCode))

def p1x58y65Code := polish 1 58 14 p1x58y65Base.val
set_option maxRecDepth 8000 in
def p1x58y65 : Cache p1x58y65Code := fromSum (Eq.refl (1+p1x58y65Code))

def p1x58y82BaseCode := columnSpan 1 58 82 0x1de609ef00001000011de609ef00000000001ec40d8000001000011ec40d8000000000000f45007200001000010f45007200000000000f8202fd00001000010f8202fd00000000000fb2051800001000010fb2051800001000000fcb06d000001000010fcb06d0000010000107da0056000010000107da0056000010000107e90196000020000107e90196000010000107f10293000020000207f10293000020000107f40382000020000207f40382000020000203f70031000030000203f70031000030000203fe00d7000040000303fe00d7000040000303fc015b000050000403fc015b000050000403fe01c2000060000503fe01c2000060000501ff0022000070000601ff0022000080000601ff0074000090000701ff00740000a0000801ff00b20000b0000901ff00b2 bank1 34
set_option maxRecDepth 12000 in
def p1x58y82Base : Cache p1x58y82BaseCode := fromSum (Eq.refl (1+p1x58y82BaseCode))

def p1x58y82Code := polish 1 58 14 p1x58y82Base.val
set_option maxRecDepth 8000 in
def p1x58y82 : Cache p1x58y82Code := fromSum (Eq.refl (1+p1x58y82Code))

def p1x58y116BaseCode := columnSpan 1 58 116 0x1d1305ad00001000001d1305ad bank1 2
set_option maxRecDepth 12000 in
def p1x58y116Base : Cache p1x58y116BaseCode := fromSum (Eq.refl (1+p1x58y116BaseCode))

def p1x58y116Code := polish 1 58 13 p1x58y116Base.val
set_option maxRecDepth 8000 in
def p1x58y116 : Cache p1x58y116Code := fromSum (Eq.refl (1+p1x58y116Code))

def p1x59y0BaseCode := columnSpan 1 59 0 0x2aaab21dd600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y0Base : Cache p1x59y0BaseCode := fromSum (Eq.refl (1+p1x59y0BaseCode))

def p1x59y0Code := polish 1 59 0 p1x59y0Base.val
set_option maxRecDepth 8000 in
def p1x59y0 : Cache p1x59y0Code := fromSum (Eq.refl (1+p1x59y0Code))

def p1x59y1BaseCode := columnSpan 1 59 1 0x1555510eea000200021555610eeb000200021ae0d15555000200021ae0e155560002000221dd51ae0d0002000221dd61ae0e000200022aaaa21dd500010000 bank1 7
set_option maxRecDepth 12000 in
def p1x59y1Base : Cache p1x59y1BaseCode := fromSum (Eq.refl (1+p1x59y1BaseCode))

def p1x59y1Code := polish 1 59 0 p1x59y1Base.val
set_option maxRecDepth 8000 in
def p1x59y1 : Cache p1x59y1Code := fromSum (Eq.refl (1+p1x59y1Code))

def p1x59y8BaseCode := columnSpan 1 59 8 0x10eeb0d70700010000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y8Base : Cache p1x59y8BaseCode := fromSum (Eq.refl (1+p1x59y8BaseCode))

def p1x59y8Code := polish 1 59 0 p1x59y8Base.val
set_option maxRecDepth 8000 in
def p1x59y8 : Cache p1x59y8Code := fromSum (Eq.refl (1+p1x59y8Code))

def p1x59y9BaseCode := columnSpan 1 59 9 0xd7060aaaa000200020d7070aaab0002000210eea0d70600010000 bank1 3
set_option maxRecDepth 12000 in
def p1x59y9Base : Cache p1x59y9BaseCode := fromSum (Eq.refl (1+p1x59y9BaseCode))

def p1x59y9Code := polish 1 59 0 p1x59y9Base.val
set_option maxRecDepth 8000 in
def p1x59y9 : Cache p1x59y9Code := fromSum (Eq.refl (1+p1x59y9Code))

def p1x59y12BaseCode := columnSpan 1 59 12 0xaaab0877600010000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y12Base : Cache p1x59y12BaseCode := fromSum (Eq.refl (1+p1x59y12BaseCode))

def p1x59y12Code := polish 1 59 0 p1x59y12Base.val
set_option maxRecDepth 8000 in
def p1x59y12 : Cache p1x59y12Code := fromSum (Eq.refl (1+p1x59y12Code))

def p1x59y13BaseCode := columnSpan 1 59 13 0xaaaa0877500010000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y13Base : Cache p1x59y13BaseCode := fromSum (Eq.refl (1+p1x59y13BaseCode))

def p1x59y13Code := polish 1 59 0 p1x59y13Base.val
set_option maxRecDepth 8000 in
def p1x59y13 : Cache p1x59y13Code := fromSum (Eq.refl (1+p1x59y13Code))

def p1x59y14BaseCode := columnSpan 1 59 14 0x877606b8400010000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y14Base : Cache p1x59y14BaseCode := fromSum (Eq.refl (1+p1x59y14BaseCode))

def p1x59y14Code := polish 1 59 0 p1x59y14Base.val
set_option maxRecDepth 8000 in
def p1x59y14 : Cache p1x59y14Code := fromSum (Eq.refl (1+p1x59y14Code))

def p1x59y15BaseCode := columnSpan 1 59 15 0x6b83055550002000206b8405556000200020877506b8300010000 bank1 3
set_option maxRecDepth 12000 in
def p1x59y15Base : Cache p1x59y15BaseCode := fromSum (Eq.refl (1+p1x59y15BaseCode))

def p1x59y15Code := polish 1 59 0 p1x59y15Base.val
set_option maxRecDepth 8000 in
def p1x59y15 : Cache p1x59y15Code := fromSum (Eq.refl (1+p1x59y15Code))

def p1x59y18BaseCode := columnSpan 1 59 18 0x5556043bb00020000 bank1 1
set_option maxRecDepth 12000 in
def p1x59y18Base : Cache p1x59y18BaseCode := fromSum (Eq.refl (1+p1x59y18BaseCode))

def p1x59y18Code := polish 1 59 14 p1x59y18Base.val
set_option maxRecDepth 8000 in
def p1x59y18 : Cache p1x59y18Code := fromSum (Eq.refl (1+p1x59y18Code))

def p1x59y19BaseCode := columnSpan 1 59 19 0x43ba035c100020002043bb035c20002000205555043ba00020000 bank1 3
set_option maxRecDepth 12000 in
def p1x59y19Base : Cache p1x59y19BaseCode := fromSum (Eq.refl (1+p1x59y19BaseCode))

def p1x59y19Code := polish 1 59 14 p1x59y19Base.val
set_option maxRecDepth 8000 in
def p1x59y19 : Cache p1x59y19Code := fromSum (Eq.refl (1+p1x59y19Code))

def p1x59y22BaseCode := columnSpan 1 59 22 0x35c202aab00040001 bank1 1
set_option maxRecDepth 12000 in
def p1x59y22Base : Cache p1x59y22BaseCode := fromSum (Eq.refl (1+p1x59y22BaseCode))

def p1x59y22Code := polish 1 59 14 p1x59y22Base.val
set_option maxRecDepth 8000 in
def p1x59y22 : Cache p1x59y22Code := fromSum (Eq.refl (1+p1x59y22Code))

def p1x59y23BaseCode := columnSpan 1 59 23 0x21de01ae10001000002aaa021dd0001000002aab021de00010000035c102aaa00040001 bank1 4
set_option maxRecDepth 12000 in
def p1x59y23Base : Cache p1x59y23BaseCode := fromSum (Eq.refl (1+p1x59y23BaseCode))

def p1x59y23Code := polish 1 59 14 p1x59y23Base.val
set_option maxRecDepth 8000 in
def p1x59y23 : Cache p1x59y23Code := fromSum (Eq.refl (1+p1x59y23Code))

def p1x59y27BaseCode := columnSpan 1 59 27 0x1ae1015550004000001ae10155600040000021dd01ae100010000 bank1 3
set_option maxRecDepth 12000 in
def p1x59y27Base : Cache p1x59y27BaseCode := fromSum (Eq.refl (1+p1x59y27BaseCode))

def p1x59y27Code := polish 1 59 14 p1x59y27Base.val
set_option maxRecDepth 8000 in
def p1x59y27 : Cache p1x59y27Code := fromSum (Eq.refl (1+p1x59y27Code))

def p1x59y30BaseCode := columnSpan 1 59 30 0xd7100aab00080003010ee00d7000040001010ef00d710004000101555010ee0004000101556010ef00040001 bank1 5
set_option maxRecDepth 12000 in
def p1x59y30Base : Cache p1x59y30BaseCode := fromSum (Eq.refl (1+p1x59y30BaseCode))

def p1x59y30Code := polish 1 59 14 p1x59y30Base.val
set_option maxRecDepth 8000 in
def p1x59y30 : Cache p1x59y30Code := fromSum (Eq.refl (1+p1x59y30Code))

def p1x59y35BaseCode := columnSpan 1 59 35 0x877006b80008000200878006b90008000200aaa008770008000300aab008780008000300d7000aaa00080003 bank1 5
set_option maxRecDepth 12000 in
def p1x59y35Base : Cache p1x59y35BaseCode := fromSum (Eq.refl (1+p1x59y35BaseCode))

def p1x59y35Code := polish 1 59 14 p1x59y35Base.val
set_option maxRecDepth 8000 in
def p1x59y35 : Cache p1x59y35Code := fromSum (Eq.refl (1+p1x59y35Code))

def p1x59y40BaseCode := columnSpan 1 59 40 0x43b0035c001000050043c0035c00100005005550043b00100006005560043c00100006006b80055500080000006b90055600080000 bank1 6
set_option maxRecDepth 12000 in
def p1x59y40Base : Cache p1x59y40BaseCode := fromSum (Eq.refl (1+p1x59y40BaseCode))

def p1x59y40Code := polish 1 59 14 p1x59y40Base.val
set_option maxRecDepth 8000 in
def p1x59y40 : Cache p1x59y40Code := fromSum (Eq.refl (1+p1x59y40Code))

end
end OrderTriple.Witness
