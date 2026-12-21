import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Crops08
import Conjectures.Erdos.Oai14OrderWitness.Crops09
/-
SPDX-License-Identifier: Apache-2.0

Selection of size intervals for residual coefficients.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def crops3 : List Nat := [c3z0.val,c3z1.val,c3z2.val,c3z3.val,c3z4.val]

def b3x0Code := bucket crops3 3 0 0x204002040025e0025e0029b0029b0027400274002c6002c6 1
set_option maxRecDepth 5000 in
def b3x0 : Cache b3x0Code := fromSum (Eq.refl (1+b3x0Code))

def b3x1Code := bucket crops3 3 1 0x204002040025e0025e0029b0029b0027400274002c7002c6 0
set_option maxRecDepth 5000 in
def b3x1 : Cache b3x1Code := fromSum (Eq.refl (1+b3x1Code))

def b3x2Code := bucket crops3 3 2 0x204002040025e0025e0029b0029b0027400274002c7002c7 1
set_option maxRecDepth 5000 in
def b3x2 : Cache b3x2Code := fromSum (Eq.refl (1+b3x2Code))

def b3x3Code := bucket crops3 3 3 0x204002040025e0025e0029b0029b0027500274002c7002c7 0
set_option maxRecDepth 5000 in
def b3x3 : Cache b3x3Code := fromSum (Eq.refl (1+b3x3Code))

def b3x4Code := bucket crops3 3 4 0x204002040025e0025e0029b0029b0027600275002c7002c7 0
set_option maxRecDepth 5000 in
def b3x4 : Cache b3x4Code := fromSum (Eq.refl (1+b3x4Code))

def b3x5Code := bucket crops3 3 5 0x204002040025e0025e0029c0029b0027600276002c7002c7 0
set_option maxRecDepth 5000 in
def b3x5 : Cache b3x5Code := fromSum (Eq.refl (1+b3x5Code))

def b3x6Code := bucket crops3 3 6 0x204002040025e0025e0029d0029c0027600276002c7002c7 0
set_option maxRecDepth 5000 in
def b3x6 : Cache b3x6Code := fromSum (Eq.refl (1+b3x6Code))

def b3x7Code := bucket crops3 3 7 0x20400204002600025e0029d0029d0027600276002c8002c7 2
set_option maxRecDepth 5000 in
def b3x7 : Cache b3x7Code := fromSum (Eq.refl (1+b3x7Code))

def b3x8Code := bucket crops3 3 8 0x2040020400261002600029d0029d0027600276002ca002c8 2
set_option maxRecDepth 5000 in
def b3x8 : Cache b3x8Code := fromSum (Eq.refl (1+b3x8Code))

def b3x9Code := bucket crops3 3 9 0x2040020400262002610029d0029d0027700276002cc002ca 2
set_option maxRecDepth 5000 in
def b3x9 : Cache b3x9Code := fromSum (Eq.refl (1+b3x9Code))

def b3x10Code := bucket crops3 3 10 0x2040020400263002620029d0029d0027a00277002ce002cc 3
set_option maxRecDepth 5000 in
def b3x10 : Cache b3x10Code := fromSum (Eq.refl (1+b3x10Code))

def b3x11Code := bucket crops3 3 11 0x2040020400265002630029f0029d0027c0027a002d0002ce 3
set_option maxRecDepth 5000 in
def b3x11 : Cache b3x11Code := fromSum (Eq.refl (1+b3x11Code))

def b3x12Code := bucket crops3 3 12 0x204002040026700265002a30029f0027f0027c002d3002d0 4
set_option maxRecDepth 5000 in
def b3x12 : Cache b3x12Code := fromSum (Eq.refl (1+b3x12Code))

def b3x13Code := bucket crops3 3 13 0x204002040026900267002a8002a3002840027f002d6002d3 4
set_option maxRecDepth 5000 in
def b3x13 : Cache b3x13Code := fromSum (Eq.refl (1+b3x13Code))

def b3x14Code := bucket crops3 3 14 0x206002040026e00269002ae002a80028a00284002da002d6 5
set_option maxRecDepth 5000 in
def b3x14 : Cache b3x14Code := fromSum (Eq.refl (1+b3x14Code))

def b3x15Code := bucket crops3 3 15 0x20700206002750026e002b4002ae0028f0028a002e1002da 5
set_option maxRecDepth 5000 in
def b3x15 : Cache b3x15Code := fromSum (Eq.refl (1+b3x15Code))

def b3x16Code := bucket crops3 3 16 0x208002070027e00275002bd002b4002980028f002eb002e1 6
set_option maxRecDepth 5000 in
def b3x16 : Cache b3x16Code := fromSum (Eq.refl (1+b3x16Code))

def b3x17Code := bucket crops3 3 17 0x209002080028c0027e002c5002bd002a200298002f9002eb 6
set_option maxRecDepth 5000 in
def b3x17 : Cache b3x17Code := fromSum (Eq.refl (1+b3x17Code))

def b3x18Code := bucket crops3 3 18 0x20b002090029d0028c002d3002c5002b3002a20030b002f9 7
set_option maxRecDepth 5000 in
def b3x18 : Cache b3x18Code := fromSum (Eq.refl (1+b3x18Code))

def b3x19Code := bucket crops3 3 19 0x20d0020b002b60029d002e5002d3002ca002b3003230030b 7
set_option maxRecDepth 5000 in
def b3x19 : Cache b3x19Code := fromSum (Eq.refl (1+b3x19Code))

def b3x20Code := bucket crops3 3 20 0x20f0020d002d2002b600301002e5002ed002ca0034500323 7
set_option maxRecDepth 5000 in
def b3x20 : Cache b3x20Code := fromSum (Eq.refl (1+b3x20Code))

def b3x21Code := bucket crops3 3 21 0x2160020f002f5002d2003270030100317002ed0036d00345 8
set_option maxRecDepth 5000 in
def b3x21 : Cache b3x21Code := fromSum (Eq.refl (1+b3x21Code))

def b3x22Code := bucket crops3 3 22 0x21e002160032c002f50035c003270035200317003a30036d 8
set_option maxRecDepth 5000 in
def b3x22 : Cache b3x22Code := fromSum (Eq.refl (1+b3x22Code))

def b3x23Code := bucket crops3 3 23 0x2290021e003700032c003a70035c0039e00352003f0003a3 9
set_option maxRecDepth 5000 in
def b3x23 : Cache b3x23Code := fromSum (Eq.refl (1+b3x23Code))

def b3x24Code := bucket crops3 3 24 0x23700229003d20037000406003a7004030039e00450003f0 9
set_option maxRecDepth 5000 in
def b3x24 : Cache b3x24Code := fromSum (Eq.refl (1+b3x24Code))

def b3x25Code := bucket crops3 3 25 0x24b0023700454003d200488004060048e00403004d300450 10
set_option maxRecDepth 5000 in
def b3x25 : Cache b3x25Code := fromSum (Eq.refl (1+b3x25Code))

def b3x26Code := bucket crops3 3 26 0x2620024b00508004540053500488005400048e00582004d3 10
set_option maxRecDepth 5000 in
def b3x26 : Cache b3x26Code := fromSum (Eq.refl (1+b3x26Code))

def b3x27Code := bucket crops3 3 27 0x28600262005fd005080061a0053500632005400066c00582 10
set_option maxRecDepth 5000 in
def b3x27 : Cache b3x27Code := fromSum (Eq.refl (1+b3x27Code))

def b3x28Code := bucket crops3 3 28 0x2af0028600743005fd007430061a0077600632007a60066c 11
set_option maxRecDepth 5000 in
def b3x28 : Cache b3x28Code := fromSum (Eq.refl (1+b3x28Code))

def b3x29Code := bucket crops3 3 29 0x2ea002af008f600743008db007430092d0077600944007a6 11
set_option maxRecDepth 5000 in
def b3x29 : Cache b3x29Code := fromSum (Eq.refl (1+b3x29Code))

def b3x30Code := bucket crops3 3 30 0x33f002ea00b33008f600af8008db00b740092d00b6700944 12
set_option maxRecDepth 5000 in
def b3x30 : Cache b3x30Code := fromSum (Eq.refl (1+b3x30Code))

def b3x31Code := bucket crops3 3 31 0x3b80033f00e3100b3300de300af800e7b00b7400e3e00b67 12
set_option maxRecDepth 5000 in
def b3x31 : Cache b3x31Code := fromSum (Eq.refl (1+b3x31Code))

def b3x32Code := bucket crops3 3 32 0x400003b80100000e310100000de30100000e7b0100000e3e 11
set_option maxRecDepth 5000 in
def b3x32 : Cache b3x32Code := fromSum (Eq.refl (1+b3x32Code))

def bank3 : List Nat := [b3x0.val,b3x1.val,b3x2.val,b3x3.val,b3x4.val,b3x5.val,b3x6.val,b3x7.val,b3x8.val,b3x9.val,b3x10.val,b3x11.val,b3x12.val,b3x13.val,b3x14.val,b3x15.val,b3x16.val,b3x17.val,b3x18.val,b3x19.val,b3x20.val,b3x21.val,b3x22.val,b3x23.val,b3x24.val,b3x25.val,b3x26.val,b3x27.val,b3x28.val,b3x29.val,b3x30.val,b3x31.val,b3x32.val]

end
end OrderTriple.Witness
