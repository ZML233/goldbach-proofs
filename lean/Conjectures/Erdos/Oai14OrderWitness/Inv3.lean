import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Pow3n0
/-
SPDX-License-Identifier: Apache-2.0

Complete lists indexed by height interval.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def di3a0 : List Nat := [p3x0y0.val]
def di3a1 : List Nat := [p3x1y0.val]
def di3a2 : List Nat := [p3x2y0.val]
def di3a3 : List Nat := [p3x3y0.val]
def di3a4 : List Nat := [p3x4y0.val]
def di3a5 : List Nat := [p3x5y0.val]
def di3a6 : List Nat := [p3x6y0.val]
def di3a7 : List Nat := [p3x7y0.val]
def di3a8 : List Nat := [p3x8y0.val]
def di3a9 : List Nat := [p3x9y0.val]
def di3a10 : List Nat := [p3x10y0.val]
def di3a11 : List Nat := [p3x11y0.val]
def di3a12 : List Nat := [p3x12y0.val]
def di3a13 : List Nat := [p3x13y0.val]
def di3a14 : List Nat := [p3x14y0.val]
def di3a15 : List Nat := [p3x15y0.val]
def di3a16 : List Nat := [p3x16y0.val]
def di3a17 : List Nat := [p3x17y0.val]
def di3a18 : List Nat := [p3x18y0.val]
def di3a19 : List Nat := [p3x19y0.val]
def di3a20 : List Nat := [p3x20y0.val]
def di3a21 : List Nat := [p3x21y0.val]
def di3a22 : List Nat := [p3x22y0.val]
def di3a23 : List Nat := [p3x23y0.val]
def di3a24 : List Nat := [p3x24y0.val]
def di3a25 : List Nat := [p3x25y0.val]
def di3a26 : List Nat := [p3x26y0.val]
def di3a27 : List Nat := [p3x27y0.val]
def di3a28 : List Nat := [p3x28y0.val]
def di3a29 : List Nat := [p3x29y0.val]
def di3a30 : List Nat := [p3x30y0.val,p3x30y36.val]
def di3a31 : List Nat := [p3x31y0.val,p3x31y23.val,p3x31y62.val]
def di3a32 : List Nat := [p3x32y0.val,p3x32y15.val,p3x32y35.val]

def library3 : List (List Nat) := [di3a0,di3a1,di3a2,di3a3,di3a4,di3a5,di3a6,di3a7,di3a8,di3a9,di3a10,di3a11,di3a12,di3a13,di3a14,di3a15,di3a16,di3a17,di3a18,di3a19,di3a20,di3a21,di3a22,di3a23,di3a24,di3a25,di3a26,di3a27,di3a28,di3a29,di3a30,di3a31,di3a32]

def s3x0Code := flattenBand 3 0 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x0 : Cache s3x0Code := fromSum (Eq.refl (1+s3x0Code))

def s3x1Code := flattenBand 3 1 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x1 : Cache s3x1Code := fromSum (Eq.refl (1+s3x1Code))

def s3x2Code := flattenBand 3 2 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x2 : Cache s3x2Code := fromSum (Eq.refl (1+s3x2Code))

def s3x3Code := flattenBand 3 3 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x3 : Cache s3x3Code := fromSum (Eq.refl (1+s3x3Code))

def s3x4Code := flattenBand 3 4 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x4 : Cache s3x4Code := fromSum (Eq.refl (1+s3x4Code))

def s3x5Code := flattenBand 3 5 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x5 : Cache s3x5Code := fromSum (Eq.refl (1+s3x5Code))

def s3x6Code := flattenBand 3 6 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x6 : Cache s3x6Code := fromSum (Eq.refl (1+s3x6Code))

def s3x7Code := flattenBand 3 7 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x7 : Cache s3x7Code := fromSum (Eq.refl (1+s3x7Code))

def s3x8Code := flattenBand 3 8 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x8 : Cache s3x8Code := fromSum (Eq.refl (1+s3x8Code))

def s3x9Code := flattenBand 3 9 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x9 : Cache s3x9Code := fromSum (Eq.refl (1+s3x9Code))

def s3x10Code := flattenBand 3 10 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x10 : Cache s3x10Code := fromSum (Eq.refl (1+s3x10Code))

def s3x11Code := flattenBand 3 11 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x11 : Cache s3x11Code := fromSum (Eq.refl (1+s3x11Code))

def s3x12Code := flattenBand 3 12 0x100000 0 library3
set_option maxRecDepth 10000 in
def s3x12 : Cache s3x12Code := fromSum (Eq.refl (1+s3x12Code))

def s3x13Code := flattenBand 3 13 0x100001 0 library3
set_option maxRecDepth 10000 in
def s3x13 : Cache s3x13Code := fromSum (Eq.refl (1+s3x13Code))

def s3x14Code := flattenBand 3 14 0x100001 0 library3
set_option maxRecDepth 10000 in
def s3x14 : Cache s3x14Code := fromSum (Eq.refl (1+s3x14Code))

def s3x15Code := flattenBand 3 15 0x100001 0 library3
set_option maxRecDepth 10000 in
def s3x15 : Cache s3x15Code := fromSum (Eq.refl (1+s3x15Code))

def s3x16Code := flattenBand 3 16 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x16 : Cache s3x16Code := fromSum (Eq.refl (1+s3x16Code))

def s3x17Code := flattenBand 3 17 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x17 : Cache s3x17Code := fromSum (Eq.refl (1+s3x17Code))

def s3x18Code := flattenBand 3 18 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x18 : Cache s3x18Code := fromSum (Eq.refl (1+s3x18Code))

def s3x19Code := flattenBand 3 19 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x19 : Cache s3x19Code := fromSum (Eq.refl (1+s3x19Code))

def s3x20Code := flattenBand 3 20 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x20 : Cache s3x20Code := fromSum (Eq.refl (1+s3x20Code))

def s3x21Code := flattenBand 3 21 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x21 : Cache s3x21Code := fromSum (Eq.refl (1+s3x21Code))

def s3x22Code := flattenBand 3 22 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x22 : Cache s3x22Code := fromSum (Eq.refl (1+s3x22Code))

def s3x23Code := flattenBand 3 23 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x23 : Cache s3x23Code := fromSum (Eq.refl (1+s3x23Code))

def s3x24Code := flattenBand 3 24 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x24 : Cache s3x24Code := fromSum (Eq.refl (1+s3x24Code))

def s3x25Code := flattenBand 3 25 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x25 : Cache s3x25Code := fromSum (Eq.refl (1+s3x25Code))

def s3x26Code := flattenBand 3 26 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x26 : Cache s3x26Code := fromSum (Eq.refl (1+s3x26Code))

def s3x27Code := flattenBand 3 27 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x27 : Cache s3x27Code := fromSum (Eq.refl (1+s3x27Code))

def s3x28Code := flattenBand 3 28 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x28 : Cache s3x28Code := fromSum (Eq.refl (1+s3x28Code))

def s3x29Code := flattenBand 3 29 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x29 : Cache s3x29Code := fromSum (Eq.refl (1+s3x29Code))

def s3x30Code := flattenBand 3 30 0x0 0 library3
set_option maxRecDepth 10000 in
def s3x30 : Cache s3x30Code := fromSum (Eq.refl (1+s3x30Code))

def s3x31Code := flattenBand 3 31 0x100000 0 library3
set_option maxRecDepth 10000 in
def s3x31 : Cache s3x31Code := fromSum (Eq.refl (1+s3x31Code))

def s3x32Code := flattenBand 3 32 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x32 : Cache s3x32Code := fromSum (Eq.refl (1+s3x32Code))

def s3x33Code := flattenBand 3 33 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x33 : Cache s3x33Code := fromSum (Eq.refl (1+s3x33Code))

def s3x34Code := flattenBand 3 34 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x34 : Cache s3x34Code := fromSum (Eq.refl (1+s3x34Code))

def s3x35Code := flattenBand 3 35 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x35 : Cache s3x35Code := fromSum (Eq.refl (1+s3x35Code))

def s3x36Code := flattenBand 3 36 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x36 : Cache s3x36Code := fromSum (Eq.refl (1+s3x36Code))

def s3x37Code := flattenBand 3 37 0x1000010000100000 0 library3
set_option maxRecDepth 10000 in
def s3x37 : Cache s3x37Code := fromSum (Eq.refl (1+s3x37Code))

def s3x38Code := flattenBand 3 38 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x38 : Cache s3x38Code := fromSum (Eq.refl (1+s3x38Code))

def s3x39Code := flattenBand 3 39 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x39 : Cache s3x39Code := fromSum (Eq.refl (1+s3x39Code))

def s3x40Code := flattenBand 3 40 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x40 : Cache s3x40Code := fromSum (Eq.refl (1+s3x40Code))

def s3x41Code := flattenBand 3 41 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x41 : Cache s3x41Code := fromSum (Eq.refl (1+s3x41Code))

def s3x42Code := flattenBand 3 42 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x42 : Cache s3x42Code := fromSum (Eq.refl (1+s3x42Code))

def s3x43Code := flattenBand 3 43 0x1000010000100000 0 library3
set_option maxRecDepth 10000 in
def s3x43 : Cache s3x43Code := fromSum (Eq.refl (1+s3x43Code))

def s3x44Code := flattenBand 3 44 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x44 : Cache s3x44Code := fromSum (Eq.refl (1+s3x44Code))

def s3x45Code := flattenBand 3 45 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x45 : Cache s3x45Code := fromSum (Eq.refl (1+s3x45Code))

def s3x46Code := flattenBand 3 46 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x46 : Cache s3x46Code := fromSum (Eq.refl (1+s3x46Code))

def s3x47Code := flattenBand 3 47 0x1000010000100001 0 library3
set_option maxRecDepth 10000 in
def s3x47 : Cache s3x47Code := fromSum (Eq.refl (1+s3x47Code))

def s3x48Code := flattenBand 3 48 0x1000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x48 : Cache s3x48Code := fromSum (Eq.refl (1+s3x48Code))

def s3x49Code := flattenBand 3 49 0x2000010000000000 0 library3
set_option maxRecDepth 10000 in
def s3x49 : Cache s3x49Code := fromSum (Eq.refl (1+s3x49Code))

def s3x50Code := flattenBand 3 50 0x2000020000100000 0 library3
set_option maxRecDepth 10000 in
def s3x50 : Cache s3x50Code := fromSum (Eq.refl (1+s3x50Code))

def s3x51Code := flattenBand 3 51 0x2000020000100001 0 library3
set_option maxRecDepth 10000 in
def s3x51 : Cache s3x51Code := fromSum (Eq.refl (1+s3x51Code))

def s3x52Code := flattenBand 3 52 0x2000020000100001 0 library3
set_option maxRecDepth 10000 in
def s3x52 : Cache s3x52Code := fromSum (Eq.refl (1+s3x52Code))

def s3x53Code := flattenBand 3 53 0x2000020000100001 0 library3
set_option maxRecDepth 10000 in
def s3x53 : Cache s3x53Code := fromSum (Eq.refl (1+s3x53Code))

def s3x54Code := flattenBand 3 54 0x2000020000100001 0 library3
set_option maxRecDepth 10000 in
def s3x54 : Cache s3x54Code := fromSum (Eq.refl (1+s3x54Code))

def s3x55Code := flattenBand 3 55 0x2000020000100001 0 library3
set_option maxRecDepth 10000 in
def s3x55 : Cache s3x55Code := fromSum (Eq.refl (1+s3x55Code))

def s3x56Code := flattenBand 3 56 0x2000010000400003 1 library3
set_option maxRecDepth 10000 in
def s3x56 : Cache s3x56Code := fromSum (Eq.refl (1+s3x56Code))

def s3x57Code := flattenBand 3 57 0x2000020000400004 0 library3
set_option maxRecDepth 10000 in
def s3x57 : Cache s3x57Code := fromSum (Eq.refl (1+s3x57Code))

def s3x58Code := flattenBand 3 58 0x2000020000500004 0 library3
set_option maxRecDepth 10000 in
def s3x58 : Cache s3x58Code := fromSum (Eq.refl (1+s3x58Code))

def s3x59Code := flattenBand 3 59 0x2000020000500005 0 library3
set_option maxRecDepth 10000 in
def s3x59 : Cache s3x59Code := fromSum (Eq.refl (1+s3x59Code))

def s3x60Code := flattenBand 3 60 0x2000020000500005 0 library3
set_option maxRecDepth 10000 in
def s3x60 : Cache s3x60Code := fromSum (Eq.refl (1+s3x60Code))

def s3x61Code := flattenBand 3 61 0x2000020000500005 0 library3
set_option maxRecDepth 10000 in
def s3x61 : Cache s3x61Code := fromSum (Eq.refl (1+s3x61Code))

def s3x62Code := flattenBand 3 62 0x2000020000600005 0 library3
set_option maxRecDepth 10000 in
def s3x62 : Cache s3x62Code := fromSum (Eq.refl (1+s3x62Code))

def s3x63Code := flattenBand 3 63 0x2000020000600006 0 library3
set_option maxRecDepth 10000 in
def s3x63 : Cache s3x63Code := fromSum (Eq.refl (1+s3x63Code))

def s3x64Code := flattenBand 3 64 0x6000060000200002 0 library3
set_option maxRecDepth 10000 in
def s3x64 : Cache s3x64Code := fromSum (Eq.refl (1+s3x64Code))

def s3x65Code := flattenBand 3 65 0x6000060000200002 0 library3
set_option maxRecDepth 10000 in
def s3x65 : Cache s3x65Code := fromSum (Eq.refl (1+s3x65Code))

def s3x66Code := flattenBand 3 66 0x6000060000200002 0 library3
set_option maxRecDepth 10000 in
def s3x66 : Cache s3x66Code := fromSum (Eq.refl (1+s3x66Code))

def s3x67Code := flattenBand 3 67 0x7000060000300002 1 library3
set_option maxRecDepth 10000 in
def s3x67 : Cache s3x67Code := fromSum (Eq.refl (1+s3x67Code))

def s3x68Code := flattenBand 3 68 0x8000070000400003 1 library3
set_option maxRecDepth 10000 in
def s3x68 : Cache s3x68Code := fromSum (Eq.refl (1+s3x68Code))

def s3x69Code := flattenBand 3 69 0x8000080000500004 0 library3
set_option maxRecDepth 10000 in
def s3x69 : Cache s3x69Code := fromSum (Eq.refl (1+s3x69Code))

def s3x70Code := flattenBand 3 70 0x8000080000500005 0 library3
set_option maxRecDepth 10000 in
def s3x70 : Cache s3x70Code := fromSum (Eq.refl (1+s3x70Code))

def s3x71Code := flattenBand 3 71 0x8000080000600005 0 library3
set_option maxRecDepth 10000 in
def s3x71 : Cache s3x71Code := fromSum (Eq.refl (1+s3x71Code))

def s3x72Code := flattenBand 3 72 0x6000060000700007 0 library3
set_option maxRecDepth 10000 in
def s3x72 : Cache s3x72Code := fromSum (Eq.refl (1+s3x72Code))

def s3x73Code := flattenBand 3 73 0x6000060000700007 0 library3
set_option maxRecDepth 10000 in
def s3x73 : Cache s3x73Code := fromSum (Eq.refl (1+s3x73Code))

def s3x74Code := flattenBand 3 74 0x7000060000700007 0 library3
set_option maxRecDepth 10000 in
def s3x74 : Cache s3x74Code := fromSum (Eq.refl (1+s3x74Code))

def s3x75Code := flattenBand 3 75 0x8000070000800007 1 library3
set_option maxRecDepth 10000 in
def s3x75 : Cache s3x75Code := fromSum (Eq.refl (1+s3x75Code))

def s3x76Code := flattenBand 3 76 0x8000080000800008 0 library3
set_option maxRecDepth 10000 in
def s3x76 : Cache s3x76Code := fromSum (Eq.refl (1+s3x76Code))

def s3x77Code := flattenBand 3 77 0x8000080000b00008 2 library3
set_option maxRecDepth 10000 in
def s3x77 : Cache s3x77Code := fromSum (Eq.refl (1+s3x77Code))

def s3x78Code := flattenBand 3 78 0x8000080000b0000b 0 library3
set_option maxRecDepth 10000 in
def s3x78 : Cache s3x78Code := fromSum (Eq.refl (1+s3x78Code))

def s3x79Code := flattenBand 3 79 0x8000080000d0000b 1 library3
set_option maxRecDepth 10000 in
def s3x79 : Cache s3x79Code := fromSum (Eq.refl (1+s3x79Code))

def s3x80Code := flattenBand 3 80 0xe0000d0000200002 0 library3
set_option maxRecDepth 10000 in
def s3x80 : Cache s3x80Code := fromSum (Eq.refl (1+s3x80Code))

def s3x81Code := flattenBand 3 81 0xe0000e0000400002 1 library3
set_option maxRecDepth 10000 in
def s3x81 : Cache s3x81Code := fromSum (Eq.refl (1+s3x81Code))

def s3x82Code := flattenBand 3 82 0xf0000e0000400004 0 library3
set_option maxRecDepth 10000 in
def s3x82 : Cache s3x82Code := fromSum (Eq.refl (1+s3x82Code))

def s3x83Code := flattenBand 3 83 0xf0000f0000500004 0 library3
set_option maxRecDepth 10000 in
def s3x83 : Cache s3x83Code := fromSum (Eq.refl (1+s3x83Code))

def s3x84Code := flattenBand 3 84 0xf0000f0000600005 0 library3
set_option maxRecDepth 10000 in
def s3x84 : Cache s3x84Code := fromSum (Eq.refl (1+s3x84Code))

def s3x85Code := flattenBand 3 85 0xf0000f0000600006 0 library3
set_option maxRecDepth 10000 in
def s3x85 : Cache s3x85Code := fromSum (Eq.refl (1+s3x85Code))

def s3x86Code := flattenBand 3 86 0x100000f0000900006 2 library3
set_option maxRecDepth 10000 in
def s3x86 : Cache s3x86Code := fromSum (Eq.refl (1+s3x86Code))

def s3x87Code := flattenBand 3 87 0x10000100000b00009 1 library3
set_option maxRecDepth 10000 in
def s3x87 : Cache s3x87Code := fromSum (Eq.refl (1+s3x87Code))

def s3x88Code := flattenBand 3 88 0xc0000b0000d0000c 1 library3
set_option maxRecDepth 10000 in
def s3x88 : Cache s3x88Code := fromSum (Eq.refl (1+s3x88Code))

def s3x89Code := flattenBand 3 89 0xd0000c0000d0000d 0 library3
set_option maxRecDepth 10000 in
def s3x89 : Cache s3x89Code := fromSum (Eq.refl (1+s3x89Code))

def s3x90Code := flattenBand 3 90 0xe0000d0000f0000d 2 library3
set_option maxRecDepth 10000 in
def s3x90 : Cache s3x90Code := fromSum (Eq.refl (1+s3x90Code))

def s3x91Code := flattenBand 3 91 0xf0000e0000f0000f 0 library3
set_option maxRecDepth 10000 in
def s3x91 : Cache s3x91Code := fromSum (Eq.refl (1+s3x91Code))

def s3x92Code := flattenBand 3 92 0x100000f0000f0000f 0 library3
set_option maxRecDepth 10000 in
def s3x92 : Cache s3x92Code := fromSum (Eq.refl (1+s3x92Code))

def s3x93Code := flattenBand 3 93 0x1000010000130000f 2 library3
set_option maxRecDepth 10000 in
def s3x93 : Cache s3x93Code := fromSum (Eq.refl (1+s3x93Code))

def s3x94Code := flattenBand 3 94 0x10000100001600013 2 library3
set_option maxRecDepth 10000 in
def s3x94 : Cache s3x94Code := fromSum (Eq.refl (1+s3x94Code))

def s3x95Code := flattenBand 3 95 0x10000100001900016 2 library3
set_option maxRecDepth 10000 in
def s3x95 : Cache s3x95Code := fromSum (Eq.refl (1+s3x95Code))

def s3x96Code := flattenBand 3 96 0x1b000190000300000 3 library3
set_option maxRecDepth 10000 in
def s3x96 : Cache s3x96Code := fromSum (Eq.refl (1+s3x96Code))

def s3x97Code := flattenBand 3 97 0x1c0001b0000300003 0 library3
set_option maxRecDepth 10000 in
def s3x97 : Cache s3x97Code := fromSum (Eq.refl (1+s3x97Code))

def s3x98Code := flattenBand 3 98 0x1e0001c0000400003 2 library3
set_option maxRecDepth 10000 in
def s3x98 : Cache s3x98Code := fromSum (Eq.refl (1+s3x98Code))

def s3x99Code := flattenBand 3 99 0x200001e0000600004 2 library3
set_option maxRecDepth 10000 in
def s3x99 : Cache s3x99Code := fromSum (Eq.refl (1+s3x99Code))

def s3x100Code := flattenBand 3 100 0x20000200000a00006 2 library3
set_option maxRecDepth 10000 in
def s3x100 : Cache s3x100Code := fromSum (Eq.refl (1+s3x100Code))

def s3x101Code := flattenBand 3 101 0x20000200000c0000a 1 library3
set_option maxRecDepth 10000 in
def s3x101 : Cache s3x101Code := fromSum (Eq.refl (1+s3x101Code))

def s3x102Code := flattenBand 3 102 0x2000020000110000c 3 library3
set_option maxRecDepth 10000 in
def s3x102 : Cache s3x102Code := fromSum (Eq.refl (1+s3x102Code))

def s3x103Code := flattenBand 3 103 0x20000200001400011 2 library3
set_option maxRecDepth 10000 in
def s3x103 : Cache s3x103Code := fromSum (Eq.refl (1+s3x103Code))

def s3x104Code := flattenBand 3 104 0x16000140001400013 2 library3
set_option maxRecDepth 10000 in
def s3x104 : Cache s3x104Code := fromSum (Eq.refl (1+s3x104Code))

def s3x105Code := flattenBand 3 105 0x1a000160001600014 3 library3
set_option maxRecDepth 10000 in
def s3x105 : Cache s3x105Code := fromSum (Eq.refl (1+s3x105Code))

def s3x106Code := flattenBand 3 106 0x1d0001a0001800016 3 library3
set_option maxRecDepth 10000 in
def s3x106 : Cache s3x106Code := fromSum (Eq.refl (1+s3x106Code))

def s3x107Code := flattenBand 3 107 0x1e0001d0001900018 1 library3
set_option maxRecDepth 10000 in
def s3x107 : Cache s3x107Code := fromSum (Eq.refl (1+s3x107Code))

def s3x108Code := flattenBand 3 108 0x1f0001e0001c00019 2 library3
set_option maxRecDepth 10000 in
def s3x108 : Cache s3x108Code := fromSum (Eq.refl (1+s3x108Code))

def s3x109Code := flattenBand 3 109 0x1f0001f000230001c 3 library3
set_option maxRecDepth 10000 in
def s3x109 : Cache s3x109Code := fromSum (Eq.refl (1+s3x109Code))

def s3x110Code := flattenBand 3 110 0x200001f0002500023 2 library3
set_option maxRecDepth 10000 in
def s3x110 : Cache s3x110Code := fromSum (Eq.refl (1+s3x110Code))

def s3x111Code := flattenBand 3 111 0x20000200002c00025 3 library3
set_option maxRecDepth 10000 in
def s3x111 : Cache s3x111Code := fromSum (Eq.refl (1+s3x111Code))

def s3x112Code := flattenBand 3 112 0x300002c000400003c 3 library3
set_option maxRecDepth 10000 in
def s3x112 : Cache s3x112Code := fromSum (Eq.refl (1+s3x112Code))

def s3x113Code := flattenBand 3 113 0x34000300004200040 3 library3
set_option maxRecDepth 10000 in
def s3x113 : Cache s3x113Code := fromSum (Eq.refl (1+s3x113Code))

def s3x114Code := flattenBand 3 114 0x39000340004400042 3 library3
set_option maxRecDepth 10000 in
def s3x114 : Cache s3x114Code := fromSum (Eq.refl (1+s3x114Code))

def s3x115Code := flattenBand 3 115 0x3b000390004b00044 4 library3
set_option maxRecDepth 10000 in
def s3x115 : Cache s3x115Code := fromSum (Eq.refl (1+s3x115Code))

def s3x116Code := flattenBand 3 116 0x3e0003b0004e0004b 3 library3
set_option maxRecDepth 10000 in
def s3x116 : Cache s3x116Code := fromSum (Eq.refl (1+s3x116Code))

def s3x117Code := flattenBand 3 117 0x3f0003e000530004e 3 library3
set_option maxRecDepth 10000 in
def s3x117 : Cache s3x117Code := fromSum (Eq.refl (1+s3x117Code))

def s3x118Code := flattenBand 3 118 0x400003f0005b00053 4 library3
set_option maxRecDepth 10000 in
def s3x118 : Cache s3x118Code := fromSum (Eq.refl (1+s3x118Code))

def s3x119Code := flattenBand 3 119 0x4000040000630005b 3 library3
set_option maxRecDepth 10000 in
def s3x119 : Cache s3x119Code := fromSum (Eq.refl (1+s3x119Code))

def s3x120Code := flattenBand 3 120 0x68000630002500022 3 library3
set_option maxRecDepth 10000 in
def s3x120 : Cache s3x120Code := fromSum (Eq.refl (1+s3x120Code))

def s3x121Code := flattenBand 3 121 0x6d000680002900025 4 library3
set_option maxRecDepth 10000 in
def s3x121 : Cache s3x121Code := fromSum (Eq.refl (1+s3x121Code))

def s3x122Code := flattenBand 3 122 0x720006d0002c00029 3 library3
set_option maxRecDepth 10000 in
def s3x122 : Cache s3x122Code := fromSum (Eq.refl (1+s3x122Code))

def s3x123Code := flattenBand 3 123 0x7a00072000300002c 4 library3
set_option maxRecDepth 10000 in
def s3x123 : Cache s3x123Code := fromSum (Eq.refl (1+s3x123Code))

def s3x124Code := flattenBand 3 124 0x7e0007a0003600030 4 library3
set_option maxRecDepth 10000 in
def s3x124 : Cache s3x124Code := fromSum (Eq.refl (1+s3x124Code))

def s3x125Code := flattenBand 3 125 0x800007e0003e00036 4 library3
set_option maxRecDepth 10000 in
def s3x125 : Cache s3x125Code := fromSum (Eq.refl (1+s3x125Code))

def s3x126Code := flattenBand 3 126 0x80000800004a0003e 4 library3
set_option maxRecDepth 10000 in
def s3x126 : Cache s3x126Code := fromSum (Eq.refl (1+s3x126Code))

def s3x127Code := flattenBand 3 127 0x8000080000570004a 4 library3
set_option maxRecDepth 10000 in
def s3x127 : Cache s3x127Code := fromSum (Eq.refl (1+s3x127Code))

def s3x128Code := flattenBand 3 128 0x5d000570007800072 4 library3
set_option maxRecDepth 10000 in
def s3x128 : Cache s3x128Code := fromSum (Eq.refl (1+s3x128Code))

def s3x129Code := flattenBand 3 129 0x640005d0007a00078 4 library3
set_option maxRecDepth 10000 in
def s3x129 : Cache s3x129Code := fromSum (Eq.refl (1+s3x129Code))

def s3x130Code := flattenBand 3 130 0x6f00064000820007a 5 library3
set_option maxRecDepth 10000 in
def s3x130 : Cache s3x130Code := fromSum (Eq.refl (1+s3x130Code))

def s3x131Code := flattenBand 3 131 0x770006f0008600082 4 library3
set_option maxRecDepth 10000 in
def s3x131 : Cache s3x131Code := fromSum (Eq.refl (1+s3x131Code))

def s3x132Code := flattenBand 3 132 0x7c000770009000086 4 library3
set_option maxRecDepth 10000 in
def s3x132 : Cache s3x132Code := fromSum (Eq.refl (1+s3x132Code))

def s3x133Code := flattenBand 3 133 0x7e0007c0009e00090 4 library3
set_option maxRecDepth 10000 in
def s3x133 : Cache s3x133Code := fromSum (Eq.refl (1+s3x133Code))

def s3x134Code := flattenBand 3 134 0x800007e000af0009e 5 library3
set_option maxRecDepth 10000 in
def s3x134 : Cache s3x134Code := fromSum (Eq.refl (1+s3x134Code))

def s3x135Code := flattenBand 3 135 0x8000080000c0000af 5 library3
set_option maxRecDepth 10000 in
def s3x135 : Cache s3x135Code := fromSum (Eq.refl (1+s3x135Code))

def s3x136Code := flattenBand 3 136 0xcf000c00003a00036 5 library3
set_option maxRecDepth 10000 in
def s3x136 : Cache s3x136Code := fromSum (Eq.refl (1+s3x136Code))

def s3x137Code := flattenBand 3 137 0xdc000cf0003f0003a 5 library3
set_option maxRecDepth 10000 in
def s3x137 : Cache s3x137Code := fromSum (Eq.refl (1+s3x137Code))

def s3x138Code := flattenBand 3 138 0xe8000dc000480003f 5 library3
set_option maxRecDepth 10000 in
def s3x138 : Cache s3x138Code := fromSum (Eq.refl (1+s3x138Code))

def s3x139Code := flattenBand 3 139 0xf4000e80005000048 5 library3
set_option maxRecDepth 10000 in
def s3x139 : Cache s3x139Code := fromSum (Eq.refl (1+s3x139Code))

def s3x140Code := flattenBand 3 140 0xf8000f40006500050 5 library3
set_option maxRecDepth 10000 in
def s3x140 : Cache s3x140Code := fromSum (Eq.refl (1+s3x140Code))

def s3x141Code := flattenBand 3 141 0xfc000f80007700065 5 library3
set_option maxRecDepth 10000 in
def s3x141 : Cache s3x141Code := fromSum (Eq.refl (1+s3x141Code))

def s3x142Code := flattenBand 3 142 0x100000fc0008d00077 5 library3
set_option maxRecDepth 10000 in
def s3x142 : Cache s3x142Code := fromSum (Eq.refl (1+s3x142Code))

def s3x143Code := flattenBand 3 143 0x10000100000a10008d 5 library3
set_option maxRecDepth 10000 in
def s3x143 : Cache s3x143Code := fromSum (Eq.refl (1+s3x143Code))

def s3x144Code := flattenBand 3 144 0xb3000a1000dc000d6 5 library3
set_option maxRecDepth 10000 in
def s3x144 : Cache s3x144Code := fromSum (Eq.refl (1+s3x144Code))

def s3x145Code := flattenBand 3 145 0xc9000b3000e8000dc 6 library3
set_option maxRecDepth 10000 in
def s3x145 : Cache s3x145Code := fromSum (Eq.refl (1+s3x145Code))

def s3x146Code := flattenBand 3 146 0xda000c9000f3000e8 5 library3
set_option maxRecDepth 10000 in
def s3x146 : Cache s3x146Code := fromSum (Eq.refl (1+s3x146Code))

def s3x147Code := flattenBand 3 147 0xea000da00102000f3 5 library3
set_option maxRecDepth 10000 in
def s3x147 : Cache s3x147Code := fromSum (Eq.refl (1+s3x147Code))

def s3x148Code := flattenBand 3 148 0xf5000ea0011300102 5 library3
set_option maxRecDepth 10000 in
def s3x148 : Cache s3x148Code := fromSum (Eq.refl (1+s3x148Code))

def s3x149Code := flattenBand 3 149 0xfc000f50013300113 6 library3
set_option maxRecDepth 10000 in
def s3x149 : Cache s3x149Code := fromSum (Eq.refl (1+s3x149Code))

def s3x150Code := flattenBand 3 150 0xff000fc0014d00133 5 library3
set_option maxRecDepth 10000 in
def s3x150 : Cache s3x150Code := fromSum (Eq.refl (1+s3x150Code))

def s3x151Code := flattenBand 3 151 0x100000ff001740014d 6 library3
set_option maxRecDepth 10000 in
def s3x151 : Cache s3x151Code := fromSum (Eq.refl (1+s3x151Code))

def s3x152Code := flattenBand 3 152 0x190001740005c00052 6 library3
set_option maxRecDepth 10000 in
def s3x152 : Cache s3x152Code := fromSum (Eq.refl (1+s3x152Code))

def s3x153Code := flattenBand 3 153 0x1ab001900006a0005c 6 library3
set_option maxRecDepth 10000 in
def s3x153 : Cache s3x153Code := fromSum (Eq.refl (1+s3x153Code))

def s3x154Code := flattenBand 3 154 0x1c7001ab000780006a 6 library3
set_option maxRecDepth 10000 in
def s3x154 : Cache s3x154Code := fromSum (Eq.refl (1+s3x154Code))

def s3x155Code := flattenBand 3 155 0x1df001c70008b00078 6 library3
set_option maxRecDepth 10000 in
def s3x155 : Cache s3x155Code := fromSum (Eq.refl (1+s3x155Code))

def s3x156Code := flattenBand 3 156 0x1f1001df000a90008b 6 library3
set_option maxRecDepth 10000 in
def s3x156 : Cache s3x156Code := fromSum (Eq.refl (1+s3x156Code))

def s3x157Code := flattenBand 3 157 0x1fa001f1000d2000a9 6 library3
set_option maxRecDepth 10000 in
def s3x157 : Cache s3x157Code := fromSum (Eq.refl (1+s3x157Code))

def s3x158Code := flattenBand 3 158 0x200001fa00102000d2 6 library3
set_option maxRecDepth 10000 in
def s3x158 : Cache s3x158Code := fromSum (Eq.refl (1+s3x158Code))

def s3x159Code := flattenBand 3 159 0x200002000013400102 6 library3
set_option maxRecDepth 10000 in
def s3x159 : Cache s3x159Code := fromSum (Eq.refl (1+s3x159Code))

def s3x160Code := flattenBand 3 160 0x15d001340019e0018d 6 library3
set_option maxRecDepth 10000 in
def s3x160 : Cache s3x160Code := fromSum (Eq.refl (1+s3x160Code))

def s3x161Code := flattenBand 3 161 0x1870015d001ae0019e 6 library3
set_option maxRecDepth 10000 in
def s3x161 : Cache s3x161Code := fromSum (Eq.refl (1+s3x161Code))

def s3x162Code := flattenBand 3 162 0x1ac00187001c5001ae 6 library3
set_option maxRecDepth 10000 in
def s3x162 : Cache s3x162Code := fromSum (Eq.refl (1+s3x162Code))

def s3x163Code := flattenBand 3 163 0x1d0001ac001d9001c5 6 library3
set_option maxRecDepth 10000 in
def s3x163 : Cache s3x163Code := fromSum (Eq.refl (1+s3x163Code))

def s3x164Code := flattenBand 3 164 0x1e9001d00020f001d9 7 library3
set_option maxRecDepth 10000 in
def s3x164 : Cache s3x164Code := fromSum (Eq.refl (1+s3x164Code))

def s3x165Code := flattenBand 3 165 0x1f3001e90024b0020f 7 library3
set_option maxRecDepth 10000 in
def s3x165 : Cache s3x165Code := fromSum (Eq.refl (1+s3x165Code))

def s3x166Code := flattenBand 3 166 0x200001f3002860024b 7 library3
set_option maxRecDepth 10000 in
def s3x166 : Cache s3x166Code := fromSum (Eq.refl (1+s3x166Code))

def s3x167Code := flattenBand 3 167 0x20000200002d200286 7 library3
set_option maxRecDepth 10000 in
def s3x167 : Cache s3x167Code := fromSum (Eq.refl (1+s3x167Code))

def s3x168Code := flattenBand 3 168 0x311002d20009800083 7 library3
set_option maxRecDepth 10000 in
def s3x168 : Cache s3x168Code := fromSum (Eq.refl (1+s3x168Code))

def s3x169Code := flattenBand 3 169 0x34a00311000ac00098 7 library3
set_option maxRecDepth 10000 in
def s3x169 : Cache s3x169Code := fromSum (Eq.refl (1+s3x169Code))

def s3x170Code := flattenBand 3 170 0x3830034a000ca000ac 7 library3
set_option maxRecDepth 10000 in
def s3x170 : Cache s3x170Code := fromSum (Eq.refl (1+s3x170Code))

def s3x171Code := flattenBand 3 171 0x3bb00383000f3000ca 7 library3
set_option maxRecDepth 10000 in
def s3x171 : Cache s3x171Code := fromSum (Eq.refl (1+s3x171Code))

def s3x172Code := flattenBand 3 172 0x3dd003bb00135000f3 7 library3
set_option maxRecDepth 10000 in
def s3x172 : Cache s3x172Code := fromSum (Eq.refl (1+s3x172Code))

def s3x173Code := flattenBand 3 173 0x3ee003dd0018600135 7 library3
set_option maxRecDepth 10000 in
def s3x173 : Cache s3x173Code := fromSum (Eq.refl (1+s3x173Code))

def s3x174Code := flattenBand 3 174 0x3fe003ee001df00186 7 library3
set_option maxRecDepth 10000 in
def s3x174 : Cache s3x174Code := fromSum (Eq.refl (1+s3x174Code))

def s3x175Code := flattenBand 3 175 0x400003fe0024b001df 7 library3
set_option maxRecDepth 10000 in
def s3x175 : Cache s3x175Code := fromSum (Eq.refl (1+s3x175Code))

def s3x176Code := flattenBand 3 176 0x2a40024b0030e002ee 7 library3
set_option maxRecDepth 10000 in
def s3x176 : Cache s3x176Code := fromSum (Eq.refl (1+s3x176Code))

def s3x177Code := flattenBand 3 177 0x2fa002a4003300030e 7 library3
set_option maxRecDepth 10000 in
def s3x177 : Cache s3x177Code := fromSum (Eq.refl (1+s3x177Code))

def s3x178Code := flattenBand 3 178 0x34c002fa0035c00330 7 library3
set_option maxRecDepth 10000 in
def s3x178 : Cache s3x178Code := fromSum (Eq.refl (1+s3x178Code))

def s3x179Code := flattenBand 3 179 0x39d0034c003970035c 8 library3
set_option maxRecDepth 10000 in
def s3x179 : Cache s3x179Code := fromSum (Eq.refl (1+s3x179Code))

def s3x180Code := flattenBand 3 180 0x3cd0039d003eb00397 8 library3
set_option maxRecDepth 10000 in
def s3x180 : Cache s3x180Code := fromSum (Eq.refl (1+s3x180Code))

def s3x181Code := flattenBand 3 181 0x3ec003cd0045e003eb 8 library3
set_option maxRecDepth 10000 in
def s3x181 : Cache s3x181Code := fromSum (Eq.refl (1+s3x181Code))

def s3x182Code := flattenBand 3 182 0x3fd003ec004e20045e 8 library3
set_option maxRecDepth 10000 in
def s3x182 : Cache s3x182Code := fromSum (Eq.refl (1+s3x182Code))

def s3x183Code := flattenBand 3 183 0x400003fd00588004e2 8 library3
set_option maxRecDepth 10000 in
def s3x183 : Cache s3x183Code := fromSum (Eq.refl (1+s3x183Code))

def s3x184Code := flattenBand 3 184 0x60300588000d7000ae 8 library3
set_option maxRecDepth 10000 in
def s3x184 : Cache s3x184Code := fromSum (Eq.refl (1+s3x184Code))

def s3x185Code := flattenBand 3 185 0x687006030010f000d7 8 library3
set_option maxRecDepth 10000 in
def s3x185 : Cache s3x185Code := fromSum (Eq.refl (1+s3x185Code))

def s3x186Code := flattenBand 3 186 0x6fb00687001470010f 8 library3
set_option maxRecDepth 10000 in
def s3x186 : Cache s3x186Code := fromSum (Eq.refl (1+s3x186Code))

def s3x187Code := flattenBand 3 187 0x76d006fb0019a00147 8 library3
set_option maxRecDepth 10000 in
def s3x187 : Cache s3x187Code := fromSum (Eq.refl (1+s3x187Code))

def s3x188Code := flattenBand 3 188 0x7b40076d002160019a 8 library3
set_option maxRecDepth 10000 in
def s3x188 : Cache s3x188Code := fromSum (Eq.refl (1+s3x188Code))

def s3x189Code := flattenBand 3 189 0x7e1007b4002b700216 8 library3
set_option maxRecDepth 10000 in
def s3x189 : Cache s3x189Code := fromSum (Eq.refl (1+s3x189Code))

def s3x190Code := flattenBand 3 190 0x7fe007e100377002b7 8 library3
set_option maxRecDepth 10000 in
def s3x190 : Cache s3x190Code := fromSum (Eq.refl (1+s3x190Code))

def s3x191Code := flattenBand 3 191 0x800007fe0045d00377 8 library3
set_option maxRecDepth 10000 in
def s3x191 : Cache s3x191Code := fromSum (Eq.refl (1+s3x191Code))

def s3x192Code := flattenBand 3 192 0x5190045d005b700582 8 library3
set_option maxRecDepth 10000 in
def s3x192 : Cache s3x192Code := fromSum (Eq.refl (1+s3x192Code))

def s3x193Code := flattenBand 3 193 0x5d500519005f5005b7 8 library3
set_option maxRecDepth 10000 in
def s3x193 : Cache s3x193Code := fromSum (Eq.refl (1+s3x193Code))

def s3x194Code := flattenBand 3 194 0x686005d50064e005f5 9 library3
set_option maxRecDepth 10000 in
def s3x194 : Cache s3x194Code := fromSum (Eq.refl (1+s3x194Code))

def s3x195Code := flattenBand 3 195 0x72c00686006c20064e 9 library3
set_option maxRecDepth 10000 in
def s3x195 : Cache s3x195Code := fromSum (Eq.refl (1+s3x195Code))

def s3x196Code := flattenBand 3 196 0x7910072c00772006c2 9 library3
set_option maxRecDepth 10000 in
def s3x196 : Cache s3x196Code := fromSum (Eq.refl (1+s3x196Code))

def s3x197Code := flattenBand 3 197 0x7cf007910086a00772 9 library3
set_option maxRecDepth 10000 in
def s3x197 : Cache s3x197Code := fromSum (Eq.refl (1+s3x197Code))

def s3x198Code := flattenBand 3 198 0x7f9007cf0097d0086a 9 library3
set_option maxRecDepth 10000 in
def s3x198 : Cache s3x198Code := fromSum (Eq.refl (1+s3x198Code))

def s3x199Code := flattenBand 3 199 0x800007f900ab60097d 9 library3
set_option maxRecDepth 10000 in
def s3x199 : Cache s3x199Code := fromSum (Eq.refl (1+s3x199Code))

def s3x200Code := flattenBand 3 200 0xbc900ab600139000ec 9 library3
set_option maxRecDepth 10000 in
def s3x200 : Cache s3x200Code := fromSum (Eq.refl (1+s3x200Code))

def s3x201Code := flattenBand 3 201 0xcd600bc90019300139 9 library3
set_option maxRecDepth 10000 in
def s3x201 : Cache s3x201Code := fromSum (Eq.refl (1+s3x201Code))

def s3x202Code := flattenBand 3 202 0xdd400cd60021400193 9 library3
set_option maxRecDepth 10000 in
def s3x202 : Cache s3x202Code := fromSum (Eq.refl (1+s3x202Code))

def s3x203Code := flattenBand 3 203 0xec100dd4002b000214 9 library3
set_option maxRecDepth 10000 in
def s3x203 : Cache s3x203Code := fromSum (Eq.refl (1+s3x203Code))

def s3x204Code := flattenBand 3 204 0xf5900ec1003c0002b0 9 library3
set_option maxRecDepth 10000 in
def s3x204 : Cache s3x204Code := fromSum (Eq.refl (1+s3x204Code))

def s3x205Code := flattenBand 3 205 0xfb500f590050a003c0 9 library3
set_option maxRecDepth 10000 in
def s3x205 : Cache s3x205Code := fromSum (Eq.refl (1+s3x205Code))

def s3x206Code := flattenBand 3 206 0xff700fb50068b0050a 9 library3
set_option maxRecDepth 10000 in
def s3x206 : Cache s3x206Code := fromSum (Eq.refl (1+s3x206Code))

def s3x207Code := flattenBand 3 207 0x100000ff7008610068b 9 library3
set_option maxRecDepth 10000 in
def s3x207 : Cache s3x207Code := fromSum (Eq.refl (1+s3x207Code))

def s3x208Code := flattenBand 3 208 0x9e60086100ac300a65 9 library3
set_option maxRecDepth 10000 in
def s3x208 : Cache s3x208Code := fromSum (Eq.refl (1+s3x208Code))

def s3x209Code := flattenBand 3 209 0xb73009e600b4500ac3 10 library3
set_option maxRecDepth 10000 in
def s3x209 : Cache s3x209Code := fromSum (Eq.refl (1+s3x209Code))

def s3x210Code := flattenBand 3 210 0xcdb00b7300bfa00b45 10 library3
set_option maxRecDepth 10000 in
def s3x210 : Cache s3x210Code := fromSum (Eq.refl (1+s3x210Code))

def s3x211Code := flattenBand 3 211 0xe3000cdb00cde00bfa 10 library3
set_option maxRecDepth 10000 in
def s3x211 : Cache s3x211Code := fromSum (Eq.refl (1+s3x211Code))

def s3x212Code := flattenBand 3 212 0xf0700e3000e5200cde 10 library3
set_option maxRecDepth 10000 in
def s3x212 : Cache s3x212Code := fromSum (Eq.refl (1+s3x212Code))

def s3x213Code := flattenBand 3 213 0xf9700f070103900e52 10 library3
set_option maxRecDepth 10000 in
def s3x213 : Cache s3x213Code := fromSum (Eq.refl (1+s3x213Code))

def s3x214Code := flattenBand 3 214 0xff700f970126701039 10 library3
set_option maxRecDepth 10000 in
def s3x214 : Cache s3x214Code := fromSum (Eq.refl (1+s3x214Code))

def s3x215Code := flattenBand 3 215 0x100000ff7014f601267 10 library3
set_option maxRecDepth 10000 in
def s3x215 : Cache s3x215Code := fromSum (Eq.refl (1+s3x215Code))

def s3x216Code := flattenBand 3 216 0x172d014f600182000f5 10 library3
set_option maxRecDepth 10000 in
def s3x216 : Cache s3x216Code := fromSum (Eq.refl (1+s3x216Code))

def s3x217Code := flattenBand 3 217 0x196b0172d0022c00182 10 library3
set_option maxRecDepth 10000 in
def s3x217 : Cache s3x217Code := fromSum (Eq.refl (1+s3x217Code))

def s3x218Code := flattenBand 3 218 0x1b6f0196b0032b0022c 10 library3
set_option maxRecDepth 10000 in
def s3x218 : Cache s3x218Code := fromSum (Eq.refl (1+s3x218Code))

def s3x219Code := flattenBand 3 219 0x1d5801b6f004760032b 10 library3
set_option maxRecDepth 10000 in
def s3x219 : Cache s3x219Code := fromSum (Eq.refl (1+s3x219Code))

def s3x220Code := flattenBand 3 220 0x1e9e01d580068000476 10 library3
set_option maxRecDepth 10000 in
def s3x220 : Cache s3x220Code := fromSum (Eq.refl (1+s3x220Code))

def s3x221Code := flattenBand 3 221 0x1f6301e9e0093300680 10 library3
set_option maxRecDepth 10000 in
def s3x221 : Cache s3x221Code := fromSum (Eq.refl (1+s3x221Code))

def s3x222Code := flattenBand 3 222 0x1ff301f6300c4c00933 10 library3
set_option maxRecDepth 10000 in
def s3x222 : Cache s3x222Code := fromSum (Eq.refl (1+s3x222Code))

def s3x223Code := flattenBand 3 223 0x200001ff30100c00c4c 10 library3
set_option maxRecDepth 10000 in
def s3x223 : Cache s3x223Code := fromSum (Eq.refl (1+s3x223Code))

def s3x224Code := flattenBand 3 224 0x134e0100c0144a013a1 10 library3
set_option maxRecDepth 10000 in
def s3x224 : Cache s3x224Code := fromSum (Eq.refl (1+s3x224Code))

def s3x225Code := flattenBand 3 225 0x16720134e015510144a 11 library3
set_option maxRecDepth 10000 in
def s3x225 : Cache s3x225Code := fromSum (Eq.refl (1+s3x225Code))

def s3x226Code := flattenBand 3 226 0x197101672016a501551 11 library3
set_option maxRecDepth 10000 in
def s3x226 : Cache s3x226Code := fromSum (Eq.refl (1+s3x226Code))

def s3x227Code := flattenBand 3 227 0x1c340197101872016a5 11 library3
set_option maxRecDepth 10000 in
def s3x227 : Cache s3x227Code := fromSum (Eq.refl (1+s3x227Code))

def s3x228Code := flattenBand 3 228 0x1dfc01c3401b6801872 11 library3
set_option maxRecDepth 10000 in
def s3x228 : Cache s3x228Code := fromSum (Eq.refl (1+s3x228Code))

def s3x229Code := flattenBand 3 229 0x1f1701dfc01f3d01b68 11 library3
set_option maxRecDepth 10000 in
def s3x229 : Cache s3x229Code := fromSum (Eq.refl (1+s3x229Code))

def s3x230Code := flattenBand 3 230 0x1fe101f17023ad01f3d 11 library3
set_option maxRecDepth 10000 in
def s3x230 : Cache s3x230Code := fromSum (Eq.refl (1+s3x230Code))

def s3x231Code := flattenBand 3 231 0x200001fe1028f7023ad 11 library3
set_option maxRecDepth 10000 in
def s3x231 : Cache s3x231Code := fromSum (Eq.refl (1+s3x231Code))

def s3x232Code := flattenBand 3 232 0x2dc3028f70017000079 11 library3
set_option maxRecDepth 10000 in
def s3x232 : Cache s3x232Code := fromSum (Eq.refl (1+s3x232Code))

def s3x233Code := flattenBand 3 233 0x324502dc3002c000170 11 library3
set_option maxRecDepth 10000 in
def s3x233 : Cache s3x233Code := fromSum (Eq.refl (1+s3x233Code))

def s3x234Code := flattenBand 3 234 0x368d03245004b5002c0 11 library3
set_option maxRecDepth 10000 in
def s3x234 : Cache s3x234Code := fromSum (Eq.refl (1+s3x234Code))

def s3x235Code := flattenBand 3 235 0x3a7d0368d0073c004b5 11 library3
set_option maxRecDepth 10000 in
def s3x235 : Cache s3x235Code := fromSum (Eq.refl (1+s3x235Code))

def s3x236Code := flattenBand 3 236 0x3d0203a7d00b8a0073c 11 library3
set_option maxRecDepth 10000 in
def s3x236 : Cache s3x236Code := fromSum (Eq.refl (1+s3x236Code))

def s3x237Code := flattenBand 3 237 0x3eaa03d02010f300b8a 11 library3
set_option maxRecDepth 10000 in
def s3x237 : Cache s3x237Code := fromSum (Eq.refl (1+s3x237Code))

def s3x238Code := flattenBand 3 238 0x3fd403eaa0173f010f3 11 library3
set_option maxRecDepth 10000 in
def s3x238 : Cache s3x238Code := fromSum (Eq.refl (1+s3x238Code))

def s3x239Code := flattenBand 3 239 0x400003fd401ed50173f 11 library3
set_option maxRecDepth 10000 in
def s3x239 : Cache s3x239Code := fromSum (Eq.refl (1+s3x239Code))

def s3x240Code := flattenBand 3 240 0x25a001ed500548004470013c000fd 12 library3
set_option maxRecDepth 10000 in
def s3x240 : Cache s3x240Code := fromSum (Eq.refl (1+s3x240Code))

def s3x241Code := flattenBand 3 241 0x2c46025a00068d00548001d40013c 12 library3
set_option maxRecDepth 10000 in
def s3x241 : Cache s3x241Code := fromSum (Eq.refl (1+s3x241Code))

def s3x242Code := flattenBand 3 242 0x325302c46008230068d00319001d4 12 library3
set_option maxRecDepth 10000 in
def s3x242 : Cache s3x242Code := fromSum (Eq.refl (1+s3x242Code))

def s3x243Code := flattenBand 3 243 0x37f603253009d000823004eb00319 12 library3
set_option maxRecDepth 10000 in
def s3x243 : Cache s3x243Code := fromSum (Eq.refl (1+s3x243Code))

def s3x244Code := flattenBand 3 244 0x3ba7037f600c06009d0008da004eb 12 library3
set_option maxRecDepth 10000 in
def s3x244 : Cache s3x244Code := fromSum (Eq.refl (1+s3x244Code))

def s3x245Code := flattenBand 3 245 0x3e1303ba700ebd00c0600ddf008da 12 library3
set_option maxRecDepth 10000 in
def s3x245 : Cache s3x245Code := fromSum (Eq.refl (1+s3x245Code))

def s3x246Code := flattenBand 3 246 0x3fc903e13011c600ebd013ba00ddf 12 library3
set_option maxRecDepth 10000 in
def s3x246 : Cache s3x246Code := fromSum (Eq.refl (1+s3x246Code))

def s3x247Code := flattenBand 3 247 0x400003fc901535011c601b23013ba 12 library3
set_option maxRecDepth 10000 in
def s3x247 : Cache s3x247Code := fromSum (Eq.refl (1+s3x247Code))

def s3x248Code := flattenBand 3 248 0x175c01535022b001b2300517003c0009b0009610013f00112 12 library3
set_option maxRecDepth 10000 in
def s3x248 : Cache s3x248Code := fromSum (Eq.refl (1+s3x248Code))

def s3x249Code := flattenBand 3 249 0x19860175c02a10022b0006810051700a91009b00019b0013f 12 library3
set_option maxRecDepth 10000 in
def s3x249 : Cache s3x249Code := fromSum (Eq.refl (1+s3x249Code))

def s3x250Code := flattenBand 3 250 0x1b7301986030ea02a10007f30068100c1b00a910028c0019b 12 library3
set_option maxRecDepth 10000 in
def s3x250 : Cache s3x250Code := fromSum (Eq.refl (1+s3x250Code))

def s3x251Code := flattenBand 3 251 0x1d3701b7303753030ea00967007f300e4c00c1b003f40028c 12 library3
set_option maxRecDepth 10000 in
def s3x251 : Cache s3x251Code := fromSum (Eq.refl (1+s3x251Code))

def s3x252Code := flattenBand 3 252 0x1ea601d3703b1c0375300af7009670113400e4c00803003f4 12 library3
set_option maxRecDepth 10000 in
def s3x252 : Cache s3x252Code := fromSum (Eq.refl (1+s3x252Code))

def s3x253Code := flattenBand 3 253 0x1f6801ea603ddb03b1c00c8f00af70158f0113400d1600803 12 library3
set_option maxRecDepth 10000 in
def s3x253 : Cache s3x253Code := fromSum (Eq.refl (1+s3x253Code))

def s3x254Code := flattenBand 3 254 0x1fe201f6803fc503ddb00e3400c8f01ac70158f012ed00d16 12 library3
set_option maxRecDepth 10000 in
def s3x254 : Cache s3x254Code := fromSum (Eq.refl (1+s3x254Code))

def s3x255Code := flattenBand 3 255 0x200001fe20400003fc50100000e340212601ac701a59012ed 12 library3
set_option maxRecDepth 10000 in
def s3x255 : Cache s3x255Code := fromSum (Eq.refl (1+s3x255Code))

def s3x256Code := flattenBand 3 256 0x100001000027a302126021f401a5900d1200b230028d002240026c00252 13 library3
set_option maxRecDepth 10000 in
def s3x256 : Cache s3x256Code := fromSum (Eq.refl (1+s3x256Code))

def s3x257Code := flattenBand 3 257 0x10000100002d97027a3029a4021f400f9600d12003920028d002980026c 13 library3
set_option maxRecDepth 10000 in
def s3x257 : Cache s3x257Code := fromSum (Eq.refl (1+s3x257Code))

def s3x258Code := flattenBand 3 258 0x100001000032e002d97030de029a4012a300f960054c003920035200298 13 library3
set_option maxRecDepth 10000 in
def s3x258 : Cache s3x258Code := fromSum (Eq.refl (1+s3x258Code))

def s3x259Code := flattenBand 3 259 0x100001000037a2032e0037d3030de0164d012a3007bb0054c0045e00352 13 library3
set_option maxRecDepth 10000 in
def s3x259 : Cache s3x259Code := fromSum (Eq.refl (1+s3x259Code))

def shelves3 : List Nat := [s3x0.val,s3x1.val,s3x2.val,s3x3.val,s3x4.val,s3x5.val,s3x6.val,s3x7.val,s3x8.val,s3x9.val,s3x10.val,s3x11.val,s3x12.val,s3x13.val,s3x14.val,s3x15.val,s3x16.val,s3x17.val,s3x18.val,s3x19.val,s3x20.val,s3x21.val,s3x22.val,s3x23.val,s3x24.val,s3x25.val,s3x26.val,s3x27.val,s3x28.val,s3x29.val,s3x30.val,s3x31.val,s3x32.val,s3x33.val,s3x34.val,s3x35.val,s3x36.val,s3x37.val,s3x38.val,s3x39.val,s3x40.val,s3x41.val,s3x42.val,s3x43.val,s3x44.val,s3x45.val,s3x46.val,s3x47.val,s3x48.val,s3x49.val,s3x50.val,s3x51.val,s3x52.val,s3x53.val,s3x54.val,s3x55.val,s3x56.val,s3x57.val,s3x58.val,s3x59.val,s3x60.val,s3x61.val,s3x62.val,s3x63.val,s3x64.val,s3x65.val,s3x66.val,s3x67.val,s3x68.val,s3x69.val,s3x70.val,s3x71.val,s3x72.val,s3x73.val,s3x74.val,s3x75.val,s3x76.val,s3x77.val,s3x78.val,s3x79.val,s3x80.val,s3x81.val,s3x82.val,s3x83.val,s3x84.val,s3x85.val,s3x86.val,s3x87.val,s3x88.val,s3x89.val,s3x90.val,s3x91.val,s3x92.val,s3x93.val,s3x94.val,s3x95.val,s3x96.val,s3x97.val,s3x98.val,s3x99.val,s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val]

end
end OrderTriple.Witness
