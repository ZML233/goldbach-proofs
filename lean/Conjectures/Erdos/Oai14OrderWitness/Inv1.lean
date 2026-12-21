import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Pow1n0
import Conjectures.Erdos.Oai14OrderWitness.Pow1n1
import Conjectures.Erdos.Oai14OrderWitness.Pow1n2
import Conjectures.Erdos.Oai14OrderWitness.Pow1n3
/-
SPDX-License-Identifier: Apache-2.0

Complete lists indexed by height interval.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def di1a0 : List Nat := [p1x0y0.val]
def di1a1 : List Nat := [p1x1y0.val]
def di1a2 : List Nat := [p1x2y0.val]
def di1a3 : List Nat := [p1x3y0.val]
def di1a4 : List Nat := [p1x4y0.val]
def di1a5 : List Nat := [p1x5y0.val]
def di1a6 : List Nat := [p1x6y0.val]
def di1a7 : List Nat := [p1x7y0.val]
def di1a8 : List Nat := [p1x8y0.val]
def di1a9 : List Nat := [p1x9y0.val]
def di1a10 : List Nat := [p1x10y0.val]
def di1a11 : List Nat := [p1x11y0.val]
def di1a12 : List Nat := [p1x12y0.val]
def di1a13 : List Nat := [p1x13y0.val]
def di1a14 : List Nat := [p1x14y0.val]
def di1a15 : List Nat := [p1x15y0.val]
def di1a16 : List Nat := [p1x16y0.val]
def di1a17 : List Nat := [p1x17y0.val]
def di1a18 : List Nat := [p1x18y0.val]
def di1a19 : List Nat := [p1x19y0.val]
def di1a20 : List Nat := [p1x20y0.val]
def di1a21 : List Nat := [p1x21y0.val]
def di1a22 : List Nat := [p1x22y0.val]
def di1a23 : List Nat := [p1x23y0.val]
def di1a24 : List Nat := [p1x24y0.val]
def di1a25 : List Nat := [p1x25y0.val]
def di1a26 : List Nat := [p1x26y0.val]
def di1a27 : List Nat := [p1x27y0.val]
def di1a28 : List Nat := [p1x28y0.val]
def di1a29 : List Nat := [p1x29y0.val]
def di1a30 : List Nat := [p1x30y0.val]
def di1a31 : List Nat := [p1x31y0.val]
def di1a32 : List Nat := [p1x32y0.val]
def di1a33 : List Nat := [p1x33y0.val]
def di1a34 : List Nat := [p1x34y0.val]
def di1a35 : List Nat := [p1x35y0.val]
def di1a36 : List Nat := [p1x36y0.val]
def di1a37 : List Nat := [p1x37y0.val]
def di1a38 : List Nat := [p1x38y0.val]
def di1a39 : List Nat := [p1x39y0.val]
def di1a40 : List Nat := [p1x40y0.val]
def di1a41 : List Nat := [p1x41y0.val]
def di1a42 : List Nat := [p1x42y0.val]
def di1a43 : List Nat := [p1x43y0.val]
def di1a44 : List Nat := [p1x44y0.val]
def di1a45 : List Nat := [p1x45y0.val]
def di1a46 : List Nat := [p1x46y0.val]
def di1a47 : List Nat := [p1x47y0.val,p1x47y60.val]
def di1a48 : List Nat := [p1x48y0.val,p1x48y36.val]
def di1a49 : List Nat := [p1x49y0.val,p1x49y1.val,p1x49y8.val,p1x49y47.val]
def di1a50 : List Nat := [p1x50y0.val,p1x50y1.val,p1x50y8.val,p1x50y34.val]
def di1a51 : List Nat := [p1x51y0.val,p1x51y1.val,p1x51y8.val,p1x51y27.val,p1x51y71.val]
def di1a52 : List Nat := [p1x52y0.val,p1x52y1.val,p1x52y8.val,p1x52y22.val,p1x52y45.val]
def di1a53 : List Nat := [p1x53y0.val,p1x53y1.val,p1x53y8.val,p1x53y9.val,p1x53y12.val,p1x53y23.val,p1x53y42.val,p1x53y81.val]
def di1a54 : List Nat := [p1x54y0.val,p1x54y1.val,p1x54y8.val,p1x54y9.val,p1x54y12.val,p1x54y22.val,p1x54y34.val,p1x54y54.val,p1x54y97.val]
def di1a55 : List Nat := [p1x55y0.val,p1x55y1.val,p1x55y8.val,p1x55y9.val,p1x55y12.val,p1x55y13.val,p1x55y14.val,p1x55y23.val,p1x55y34.val,p1x55y49.val,p1x55y74.val]
def di1a56 : List Nat := [p1x56y0.val,p1x56y1.val,p1x56y8.val,p1x56y9.val,p1x56y12.val,p1x56y13.val,p1x56y14.val,p1x56y15.val,p1x56y18.val,p1x56y23.val,p1x56y31.val,p1x56y42.val,p1x56y56.val,p1x56y79.val]
def di1a57 : List Nat := [p1x57y0.val,p1x57y1.val,p1x57y8.val,p1x57y9.val,p1x57y12.val,p1x57y13.val,p1x57y14.val,p1x57y15.val,p1x57y18.val,p1x57y22.val,p1x57y28.val,p1x57y34.val,p1x57y42.val,p1x57y53.val,p1x57y68.val,p1x57y92.val]
def di1a58 : List Nat := [p1x58y0.val,p1x58y1.val,p1x58y8.val,p1x58y9.val,p1x58y12.val,p1x58y13.val,p1x58y14.val,p1x58y15.val,p1x58y18.val,p1x58y22.val,p1x58y25.val,p1x58y31.val,p1x58y37.val,p1x58y44.val,p1x58y53.val,p1x58y65.val,p1x58y82.val,p1x58y116.val]
def di1a59 : List Nat := [p1x59y0.val,p1x59y1.val,p1x59y8.val,p1x59y9.val,p1x59y12.val,p1x59y13.val,p1x59y14.val,p1x59y15.val,p1x59y18.val,p1x59y19.val,p1x59y22.val,p1x59y23.val,p1x59y27.val,p1x59y30.val,p1x59y35.val,p1x59y40.val,p1x59y46.val,p1x59y53.val,p1x59y62.val,p1x59y73.val,p1x59y90.val]
def di1a60 : List Nat := [p1x60y0.val,p1x60y1.val,p1x60y8.val,p1x60y9.val,p1x60y12.val,p1x60y13.val,p1x60y14.val,p1x60y15.val,p1x60y18.val,p1x60y19.val,p1x60y22.val,p1x60y23.val,p1x60y25.val,p1x60y29.val,p1x60y32.val,p1x60y36.val,p1x60y40.val,p1x60y44.val,p1x60y49.val,p1x60y55.val,p1x60y62.val,p1x60y71.val,p1x60y86.val]
def di1a61 : List Nat := [p1x61y0.val,p1x61y1.val,p1x61y8.val,p1x61y9.val,p1x61y12.val,p1x61y13.val,p1x61y14.val,p1x61y15.val,p1x61y18.val,p1x61y19.val,p1x61y22.val,p1x61y23.val,p1x61y24.val,p1x61y25.val,p1x61y26.val,p1x61y29.val,p1x61y31.val,p1x61y34.val,p1x61y37.val,p1x61y40.val,p1x61y43.val,p1x61y47.val,p1x61y52.val,p1x61y58.val,p1x61y68.val]
def di1a62 : List Nat := [p1x62y0.val,p1x62y1.val,p1x62y8.val,p1x62y9.val,p1x62y12.val,p1x62y13.val,p1x62y14.val,p1x62y15.val,p1x62y18.val,p1x62y19.val,p1x62y20.val,p1x62y23.val,p1x62y24.val,p1x62y25.val,p1x62y26.val,p1x62y27.val,p1x62y28.val,p1x62y29.val,p1x62y31.val,p1x62y34.val,p1x62y37.val,p1x62y41.val,p1x62y48.val]
def di1a63 : List Nat := [p1x63y0.val,p1x63y1.val,p1x63y8.val,p1x63y9.val,p1x63y12.val,p1x63y13.val,p1x63y14.val,p1x63y15.val,p1x63y18.val,p1x63y19.val,p1x63y22.val,p1x63y23.val]
def di1a64 : List Nat := [p1x64y0.val]

def library1 : List (List Nat) := [di1a0,di1a1,di1a2,di1a3,di1a4,di1a5,di1a6,di1a7,di1a8,di1a9,di1a10,di1a11,di1a12,di1a13,di1a14,di1a15,di1a16,di1a17,di1a18,di1a19,di1a20,di1a21,di1a22,di1a23,di1a24,di1a25,di1a26,di1a27,di1a28,di1a29,di1a30,di1a31,di1a32,di1a33,di1a34,di1a35,di1a36,di1a37,di1a38,di1a39,di1a40,di1a41,di1a42,di1a43,di1a44,di1a45,di1a46,di1a47,di1a48,di1a49,di1a50,di1a51,di1a52,di1a53,di1a54,di1a55,di1a56,di1a57,di1a58,di1a59,di1a60,di1a61,di1a62,di1a63,di1a64]

end
end OrderTriple.Witness
