import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderWitness.Pow2n0
import Conjectures.Erdos.Oai14OrderWitness.Pow2n1
/-
SPDX-License-Identifier: Apache-2.0

Complete lists indexed by height interval.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def di2a0 : List Nat := [p2x0y0.val]
def di2a1 : List Nat := [p2x1y0.val]
def di2a2 : List Nat := [p2x2y0.val]
def di2a3 : List Nat := [p2x3y0.val]
def di2a4 : List Nat := [p2x4y0.val]
def di2a5 : List Nat := [p2x5y0.val]
def di2a6 : List Nat := [p2x6y0.val]
def di2a7 : List Nat := [p2x7y0.val]
def di2a8 : List Nat := [p2x8y0.val]
def di2a9 : List Nat := [p2x9y0.val]
def di2a10 : List Nat := [p2x10y0.val]
def di2a11 : List Nat := [p2x11y0.val]
def di2a12 : List Nat := [p2x12y0.val]
def di2a13 : List Nat := [p2x13y0.val]
def di2a14 : List Nat := [p2x14y0.val]
def di2a15 : List Nat := [p2x15y0.val]
def di2a16 : List Nat := [p2x16y0.val]
def di2a17 : List Nat := [p2x17y0.val]
def di2a18 : List Nat := [p2x18y0.val]
def di2a19 : List Nat := [p2x19y0.val]
def di2a20 : List Nat := [p2x20y0.val]
def di2a21 : List Nat := [p2x21y0.val]
def di2a22 : List Nat := [p2x22y0.val]
def di2a23 : List Nat := [p2x23y0.val]
def di2a24 : List Nat := [p2x24y0.val]
def di2a25 : List Nat := [p2x25y0.val]
def di2a26 : List Nat := [p2x26y0.val]
def di2a27 : List Nat := [p2x27y0.val]
def di2a28 : List Nat := [p2x28y0.val]
def di2a29 : List Nat := [p2x29y0.val]
def di2a30 : List Nat := [p2x30y0.val]
def di2a31 : List Nat := [p2x31y0.val]
def di2a32 : List Nat := [p2x32y0.val]
def di2a33 : List Nat := [p2x33y0.val]
def di2a34 : List Nat := [p2x34y0.val]
def di2a35 : List Nat := [p2x35y0.val]
def di2a36 : List Nat := [p2x36y0.val]
def di2a37 : List Nat := [p2x37y0.val]
def di2a38 : List Nat := [p2x38y0.val]
def di2a39 : List Nat := [p2x39y0.val]
def di2a40 : List Nat := [p2x40y0.val]
def di2a41 : List Nat := [p2x41y0.val]
def di2a42 : List Nat := [p2x42y0.val]
def di2a43 : List Nat := [p2x43y0.val,p2x43y86.val]
def di2a44 : List Nat := [p2x44y0.val,p2x44y53.val]
def di2a45 : List Nat := [p2x45y0.val,p2x45y40.val]
def di2a46 : List Nat := [p2x46y0.val,p2x46y31.val,p2x46y81.val]
def di2a47 : List Nat := [p2x47y0.val,p2x47y25.val,p2x47y52.val]
def di2a48 : List Nat := [p2x48y0.val,p2x48y21.val,p2x48y39.val,p2x48y69.val]
def di2a49 : List Nat := [p2x49y0.val,p2x49y18.val,p2x49y31.val,p2x49y48.val,p2x49y76.val]
def di2a50 : List Nat := [p2x50y0.val,p2x50y15.val,p2x50y25.val,p2x50y36.val,p2x50y51.val,p2x50y75.val]
def di2a51 : List Nat := [p2x51y0.val,p2x51y13.val,p2x51y21.val,p2x51y29.val,p2x51y38.val,p2x51y50.val,p2x51y66.val,p2x51y102.val]
def di2a52 : List Nat := [p2x52y0.val,p2x52y7.val,p2x52y8.val,p2x52y14.val,p2x52y20.val,p2x52y26.val,p2x52y33.val,p2x52y41.val,p2x52y51.val,p2x52y65.val]
def di2a53 : List Nat := [p2x53y0.val,p2x53y7.val,p2x53y8.val,p2x53y9.val,p2x53y10.val,p2x53y15.val,p2x53y20.val,p2x53y25.val,p2x53y30.val,p2x53y36.val,p2x53y42.val,p2x53y51.val,p2x53y73.val]
def di2a54 : List Nat := [p2x54y0.val,p2x54y7.val,p2x54y8.val,p2x54y9.val,p2x54y10.val,p2x54y11.val,p2x54y12.val,p2x54y16.val,p2x54y20.val,p2x54y24.val,p2x54y28.val,p2x54y32.val,p2x54y42.val]
def di2a55 : List Nat := [p2x55y0.val,p2x55y7.val,p2x55y8.val,p2x55y9.val,p2x55y10.val,p2x55y11.val,p2x55y12.val,p2x55y13.val,p2x55y14.val,p2x55y18.val]
def di2a56 : List Nat := [p2x56y0.val]

def library2 : List (List Nat) := [di2a0,di2a1,di2a2,di2a3,di2a4,di2a5,di2a6,di2a7,di2a8,di2a9,di2a10,di2a11,di2a12,di2a13,di2a14,di2a15,di2a16,di2a17,di2a18,di2a19,di2a20,di2a21,di2a22,di2a23,di2a24,di2a25,di2a26,di2a27,di2a28,di2a29,di2a30,di2a31,di2a32,di2a33,di2a34,di2a35,di2a36,di2a37,di2a38,di2a39,di2a40,di2a41,di2a42,di2a43,di2a44,di2a45,di2a46,di2a47,di2a48,di2a49,di2a50,di2a51,di2a52,di2a53,di2a54,di2a55,di2a56]

end
end OrderTriple.Witness
