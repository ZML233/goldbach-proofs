import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SpecGate
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Reflection
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.MirrorExtension

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev xorFourAdj (w : Nat) (U : List Nat) (x y : Fin w) : Prop :=
  ∃ d ∈ U, (x.val ^^^ d) = y.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def xorTwist (w t : Nat) (ht : t < w) (hpow : w = 8 ∨ w = 16) (x : Fin w) : Fin w :=
  ⟨x.val ^^^ t, by
    rcases hpow with rfl | rfl
    · exact Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    · exact Nat.xor_lt_two_pow (n := 4) (by omega) (by omega)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_even_tables : LayerEdgeTables 4 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨24, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨25, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨26, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨27, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨28, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨29, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨30, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨31, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨19, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨24, by decide⟩), (⟨17, by decide⟩, ⟨18, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨25, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨26, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨19, by decide⟩, ⟨27, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨28, by decide⟩), (⟨21, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨29, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨30, by decide⟩), (⟨23, by decide⟩, ⟨31, by decide⟩), (⟨24, by decide⟩, ⟨25, by decide⟩), (⟨24, by decide⟩, ⟨26, by decide⟩), (⟨24, by decide⟩, ⟨27, by decide⟩), (⟨24, by decide⟩, ⟨28, by decide⟩), (⟨25, by decide⟩, ⟨26, by decide⟩), (⟨25, by decide⟩, ⟨27, by decide⟩), (⟨25, by decide⟩, ⟨29, by decide⟩), (⟨26, by decide⟩, ⟨27, by decide⟩), (⟨26, by decide⟩, ⟨30, by decide⟩), (⟨27, by decide⟩, ⟨31, by decide⟩), (⟨28, by decide⟩, ⟨29, by decide⟩), (⟨28, by decide⟩, ⟨30, by decide⟩), (⟨28, by decide⟩, ⟨31, by decide⟩), (⟨29, by decide⟩, ⟨30, by decide⟩), (⟨29, by decide⟩, ⟨31, by decide⟩), (⟨30, by decide⟩, ⟨31, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_even_cert : SexticCert where
  v0 := [0, 3, 2, 1, 9, 13, 21, 29, 5, 7, 15, 11, 19, 27, 31, 28, 30, 6, 4, 12, 8, 10, 14, 22, 23, 20, 16, 17, 18, 26, 25, 24]
  v0Inv := [0, 3, 2, 1, 18, 8, 17, 9, 20, 4, 21, 11, 19, 5, 22, 10, 26, 27, 28, 12, 25, 6, 23, 24, 31, 30, 29, 13, 15, 7, 16, 14]
  e0 := [2, 11, 6, 9, 39, 52, 76, 26, 24, 30, 44, 45, 69, 89, 92, 91, 29, 19, 21, 35, 33, 42, 54, 77, 72, 59, 56, 61, 67, 84, 80, 5]
  v1 := [0, 2, 26, 24, 27, 25, 29, 30, 31, 23, 15, 13, 12, 14, 6, 5, 1, 3, 7, 4, 28, 20, 22, 21, 17, 19, 16, 18, 10, 11, 9, 8]
  v1Inv := [0, 16, 1, 17, 19, 15, 14, 18, 31, 30, 28, 29, 12, 11, 13, 10, 26, 24, 27, 25, 21, 23, 22, 9, 3, 5, 2, 4, 20, 6, 7, 8]
  e1 := [1, 14, 81, 82, 85, 86, 93, 95, 79, 55, 51, 46, 47, 28, 23, 8, 7, 15, 20, 22, 73, 71, 74, 63, 62, 58, 57, 43, 41, 38, 32, 4]
  v2 := [0, 1, 25, 17, 9, 10, 2, 6, 7, 31, 29, 28, 24, 16, 8, 11, 3, 27, 26, 30, 22, 18, 19, 23, 21, 20, 12, 15, 14, 13, 5, 4]
  v2Inv := [0, 1, 6, 16, 31, 30, 7, 8, 14, 4, 5, 15, 26, 29, 28, 27, 13, 3, 21, 22, 25, 24, 20, 23, 12, 2, 18, 17, 11, 10, 19, 9]
  e2 := [0, 10, 64, 40, 37, 13, 12, 27, 31, 94, 90, 83, 60, 36, 34, 16, 17, 87, 88, 78, 66, 65, 68, 75, 70, 49, 48, 53, 50, 25, 18, 3]
  owner := [(2, 0), (1, 0), (0, 0), (2, 31), (1, 31), (0, 31), (0, 2), (1, 16), (1, 15), (0, 3), (2, 1), (0, 1), (2, 6), (2, 5), (1, 1), (1, 17), (2, 15), (2, 16), (2, 30), (0, 17), (1, 18), (0, 18), (1, 19), (1, 14), (0, 8), (2, 29), (0, 7), (2, 7), (1, 13), (0, 16), (0, 9), (2, 8), (1, 30), (0, 20), (2, 14), (0, 19), (2, 13), (2, 4), (1, 29), (0, 4), (2, 3), (1, 28), (0, 21), (1, 27), (0, 10), (0, 11), (1, 11), (1, 12), (2, 26), (2, 25), (2, 28), (1, 10), (0, 5), (2, 27), (0, 22), (1, 9), (0, 26), (1, 26), (1, 25), (0, 25), (2, 12), (0, 27), (1, 24), (1, 23), (2, 2), (2, 21), (2, 20), (0, 28), (2, 22), (0, 12), (2, 24), (1, 21), (0, 24), (1, 20), (1, 22), (2, 23), (0, 6), (0, 23), (2, 19), (1, 8), (0, 30), (1, 2), (1, 3), (2, 11), (0, 29), (1, 4), (1, 5), (2, 17), (2, 18), (0, 13), (2, 10), (0, 15), (0, 14), (1, 6), (2, 9), (1, 7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_even_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_even_d2 : List Bool := [false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t0_even_transverse :
    TransverseLayerDecomp 4 8 (by decide) (by decide) fourInv_u1234_t0_even_tables.fibre fourInv_u1234_t0_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t0_even_tables fourInv_u1234_t0_even_cert fourInv_u1234_t0_even_d0 fourInv_u1234_t0_even_d1 fourInv_u1234_t0_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨16, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨17, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨18, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨19, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨20, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨21, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨22, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨23, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨19, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨17, by decide⟩, ⟨18, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_odd_cert : SexticCert where
  v0 := [0, 2, 10, 11, 19, 18, 17, 1, 3, 7, 6, 4, 12, 15, 14, 22, 20, 23, 21, 5, 13, 9, 8, 16]
  v0Inv := [0, 7, 1, 8, 11, 19, 10, 9, 22, 21, 2, 3, 12, 20, 14, 13, 23, 6, 5, 4, 16, 18, 15, 17]
  e0 := [1, 13, 41, 45, 63, 60, 10, 7, 15, 27, 19, 21, 48, 53, 54, 67, 68, 70, 26, 25, 39, 32, 36, 5]
  v1 := [0, 1, 5, 6, 2, 3, 19, 23, 22, 18, 16, 17, 21, 13, 14, 10, 9, 11, 15, 7, 4, 20, 12, 8]
  v1Inv := [0, 1, 4, 5, 20, 2, 3, 19, 23, 16, 15, 17, 22, 13, 14, 18, 10, 11, 9, 6, 21, 12, 8, 7]
  e1 := [0, 8, 23, 12, 11, 17, 65, 71, 64, 57, 56, 62, 52, 50, 42, 37, 38, 44, 30, 20, 22, 49, 35, 4]
  v2 := [0, 3, 11, 8, 10, 18, 2, 1, 9, 17, 19, 16, 20, 21, 22, 6, 14, 12, 13, 15, 23, 7, 5, 4]
  v2Inv := [0, 7, 6, 1, 23, 22, 15, 21, 3, 8, 4, 2, 17, 18, 16, 19, 11, 9, 5, 10, 12, 13, 14, 20]
  e2 := [2, 16, 34, 33, 43, 14, 6, 9, 40, 61, 58, 59, 66, 69, 29, 28, 47, 46, 51, 55, 31, 24, 18, 3]
  owner := [(1, 0), (0, 0), (2, 0), (2, 23), (1, 23), (0, 23), (2, 6), (0, 7), (1, 1), (2, 7), (0, 6), (1, 4), (1, 3), (0, 1), (2, 5), (0, 8), (2, 1), (1, 5), (2, 22), (0, 10), (1, 19), (0, 11), (1, 20), (1, 2), (2, 21), (0, 19), (0, 18), (0, 9), (2, 15), (2, 14), (1, 18), (2, 20), (0, 21), (2, 3), (2, 2), (1, 22), (0, 22), (1, 15), (1, 16), (0, 20), (2, 8), (0, 2), (1, 14), (2, 4), (1, 17), (0, 3), (2, 17), (2, 16), (0, 12), (1, 21), (1, 13), (2, 18), (1, 12), (0, 13), (0, 14), (2, 19), (1, 10), (1, 9), (2, 10), (2, 11), (0, 5), (2, 9), (1, 11), (0, 4), (1, 8), (1, 6), (2, 12), (0, 15), (0, 16), (2, 13), (0, 17), (1, 7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_odd_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_odd_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t0_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t0_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1234_t0_odd_tables.fibre fourInv_u1234_t0_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t0_odd_tables fourInv_u1234_t0_odd_cert fourInv_u1234_t0_odd_d0 fourInv_u1234_t0_odd_d1 fourInv_u1234_t0_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_even_tables : LayerEdgeTables 2 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  inverseTwist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨8, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨10, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨12, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨14, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_even_cert : SexticCert where
  v0 := [0, 3, 1, 5, 6, 2, 11, 10, 8, 9, 13, 14, 12, 15, 7, 4]
  v0Inv := [0, 2, 5, 1, 15, 3, 4, 14, 8, 9, 7, 6, 12, 10, 11, 13]
  e0 := [2, 7, 8, 23, 12, 14, 39, 33, 32, 38, 45, 43, 44, 31, 20, 3]
  v1 := [0, 1, 2, 3, 7, 6, 4, 5, 12, 13, 15, 14, 10, 9, 11, 8]
  v1Inv := [0, 1, 2, 3, 6, 7, 5, 4, 15, 13, 12, 14, 8, 9, 11, 10]
  e1 := [0, 6, 11, 15, 27, 19, 18, 25, 42, 46, 47, 40, 36, 37, 34, 4]
  v2 := [0, 2, 10, 3, 11, 15, 6, 14, 7, 5, 13, 4, 12, 8, 1, 9]
  v2Inv := [0, 14, 1, 3, 11, 9, 6, 8, 13, 15, 2, 4, 12, 10, 7, 5]
  e2 := [1, 13, 16, 17, 41, 29, 28, 30, 24, 26, 22, 21, 35, 9, 10, 5]
  owner := [(1, 0), (2, 0), (0, 0), (0, 15), (1, 15), (2, 15), (1, 1), (0, 1), (0, 2), (2, 13), (2, 14), (1, 2), (0, 4), (2, 1), (0, 5), (1, 3), (2, 2), (2, 3), (1, 6), (1, 5), (0, 14), (2, 11), (2, 10), (0, 3), (2, 8), (1, 7), (2, 9), (1, 4), (2, 6), (2, 5), (2, 7), (0, 13), (0, 8), (0, 7), (1, 14), (2, 12), (1, 12), (1, 13), (0, 9), (0, 6), (1, 11), (2, 4), (1, 8), (0, 11), (0, 12), (0, 10), (1, 9), (1, 10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_even_d0 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_even_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_even_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t1_even_transverse :
    TransverseLayerDecomp 2 8 (by decide) (by decide) fourInv_u1234_t1_even_tables.fibre fourInv_u1234_t1_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t1_even_tables fourInv_u1234_t1_even_cert fourInv_u1234_t1_even_d0 fourInv_u1234_t1_even_d1 fourInv_u1234_t1_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  inverseTwist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨17, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨16, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨19, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨18, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨21, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨20, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨23, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨22, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨19, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨17, by decide⟩, ⟨18, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_odd_cert : SexticCert where
  v0 := [0, 4, 5, 20, 21, 13, 12, 15, 7, 6, 23, 22, 14, 10, 11, 3, 18, 17, 9, 1, 2, 19, 16, 8]
  v0Inv := [0, 19, 20, 15, 1, 2, 9, 8, 23, 18, 13, 14, 6, 5, 12, 7, 22, 17, 16, 21, 3, 4, 11, 10]
  e0 := [3, 18, 26, 66, 52, 46, 48, 30, 27, 29, 71, 54, 42, 41, 16, 17, 60, 40, 9, 6, 14, 58, 36, 4]
  v1 := [0, 2, 10, 8, 9, 13, 15, 11, 19, 23, 21, 4, 7, 3, 1, 5, 6, 14, 12, 20, 22, 18, 16, 17]
  v1Inv := [0, 14, 1, 13, 11, 15, 16, 12, 3, 4, 2, 7, 18, 5, 17, 6, 22, 23, 21, 8, 19, 10, 20, 9]
  e1 := [1, 13, 33, 32, 39, 51, 44, 45, 65, 70, 22, 20, 15, 7, 8, 23, 28, 47, 49, 67, 64, 57, 56, 5]
  v2 := [0, 1, 16, 20, 23, 15, 14, 13, 5, 7, 22, 21, 17, 19, 18, 10, 9, 11, 8, 12, 4, 6, 2, 3]
  v2Inv := [0, 1, 22, 23, 20, 8, 21, 9, 18, 16, 15, 17, 19, 7, 6, 5, 2, 12, 14, 13, 3, 11, 10, 4]
  e2 := [0, 10, 59, 68, 55, 53, 50, 25, 24, 31, 69, 62, 61, 63, 43, 37, 38, 34, 35, 21, 19, 12, 11, 2]
  owner := [(2, 0), (1, 0), (2, 23), (0, 0), (0, 23), (1, 23), (0, 19), (1, 13), (1, 14), (0, 18), (2, 1), (2, 22), (2, 21), (1, 1), (0, 20), (1, 12), (0, 14), (0, 15), (0, 1), (2, 20), (1, 11), (2, 19), (1, 10), (1, 15), (2, 8), (2, 7), (0, 2), (0, 8), (1, 16), (0, 9), (0, 7), (2, 9), (1, 3), (1, 2), (2, 17), (2, 18), (0, 22), (2, 15), (2, 16), (1, 4), (0, 17), (0, 13), (0, 12), (2, 14), (1, 6), (1, 7), (0, 5), (1, 17), (0, 6), (1, 18), (2, 6), (1, 5), (0, 4), (2, 5), (0, 11), (2, 4), (1, 22), (1, 21), (0, 21), (2, 2), (0, 16), (2, 12), (2, 11), (2, 13), (1, 20), (1, 8), (0, 3), (1, 19), (2, 3), (2, 10), (1, 9), (0, 10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_odd_d0 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_odd_d1 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t1_odd_d2 : List Bool := [false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t1_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1234_t1_odd_tables.fibre fourInv_u1234_t1_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t1_odd_tables fourInv_u1234_t1_odd_cert fourInv_u1234_t1_odd_d0 fourInv_u1234_t1_odd_d1 fourInv_u1234_t1_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_even_tables : LayerEdgeTables 2 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  inverseTwist := #v[⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨12, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨13, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨14, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨15, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨8, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨9, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨10, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨7, by decide⟩, ⟨11, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_even_cert : SexticCert where
  v0 := [0, 3, 2, 1, 5, 7, 15, 11, 10, 6, 14, 13, 9, 8, 4, 12]
  v0Inv := [0, 3, 2, 1, 14, 4, 9, 5, 13, 12, 8, 7, 15, 11, 10, 6]
  e0 := [2, 11, 6, 8, 24, 31, 41, 39, 28, 29, 45, 38, 32, 21, 22, 5]
  v1 := [0, 1, 3, 15, 13, 5, 6, 4, 7, 11, 9, 10, 2, 14, 12, 8]
  v1Inv := [0, 1, 12, 2, 7, 5, 6, 8, 15, 10, 11, 9, 14, 4, 13, 3]
  e1 := [0, 7, 17, 46, 26, 23, 19, 20, 30, 37, 36, 13, 14, 43, 35, 4]
  v2 := [0, 2, 6, 7, 3, 11, 8, 10, 14, 15, 12, 13, 1, 9, 5, 4]
  v2Inv := [0, 12, 1, 4, 15, 14, 2, 3, 6, 13, 7, 5, 10, 11, 8, 9]
  e2 := [1, 12, 27, 15, 16, 34, 33, 40, 47, 44, 42, 10, 9, 25, 18, 3]
  owner := [(1, 0), (2, 0), (0, 0), (2, 15), (1, 15), (0, 15), (0, 2), (1, 1), (0, 3), (2, 12), (2, 11), (0, 1), (2, 1), (1, 11), (1, 12), (2, 3), (2, 4), (1, 2), (2, 14), (1, 6), (1, 7), (0, 13), (0, 14), (1, 5), (0, 4), (2, 13), (1, 4), (2, 2), (0, 8), (0, 9), (1, 8), (0, 5), (0, 12), (2, 6), (2, 5), (1, 14), (1, 10), (1, 9), (0, 11), (0, 7), (2, 7), (0, 6), (2, 10), (1, 13), (2, 9), (0, 10), (1, 3), (2, 8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_even_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_even_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t4_even_transverse :
    TransverseLayerDecomp 2 8 (by decide) (by decide) fourInv_u1234_t4_even_tables.fibre fourInv_u1234_t4_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t4_even_tables fourInv_u1234_t4_even_cert fourInv_u1234_t4_even_d0 fourInv_u1234_t4_even_d1 fourInv_u1234_t4_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  inverseTwist := #v[⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨20, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨21, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨22, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨23, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨16, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨17, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨18, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨19, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨19, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨17, by decide⟩, ⟨18, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_odd_cert : SexticCert where
  v0 := [0, 3, 2, 10, 18, 16, 17, 5, 1, 9, 8, 11, 19, 7, 4, 6, 14, 15, 12, 13, 21, 22, 23, 20]
  v0Inv := [0, 8, 2, 1, 14, 7, 15, 13, 10, 9, 3, 11, 18, 19, 16, 17, 5, 6, 4, 12, 23, 20, 21, 22]
  e0 := [2, 11, 13, 43, 57, 56, 26, 8, 9, 32, 34, 45, 31, 20, 19, 28, 53, 48, 46, 52, 69, 71, 68, 5]
  v1 := [0, 1, 21, 20, 12, 4, 5, 7, 6, 2, 22, 18, 17, 9, 10, 14, 13, 15, 11, 3, 23, 19, 16, 8]
  v1Inv := [0, 1, 9, 19, 5, 6, 8, 7, 23, 13, 14, 18, 4, 16, 15, 17, 22, 12, 11, 21, 3, 2, 10, 20]
  e1 := [0, 10, 66, 49, 21, 18, 24, 27, 12, 14, 64, 60, 40, 37, 42, 50, 51, 44, 16, 17, 65, 58, 36, 4]
  v2 := [0, 2, 1, 3, 7, 15, 23, 21, 17, 19, 18, 6, 5, 13, 9, 11, 10, 8, 12, 14, 22, 20, 16, 4]
  v2Inv := [0, 2, 1, 3, 23, 12, 11, 4, 17, 14, 16, 15, 18, 13, 19, 5, 22, 8, 10, 9, 21, 7, 20, 6]
  e2 := [1, 6, 7, 15, 30, 55, 70, 62, 61, 63, 29, 23, 25, 39, 38, 41, 33, 35, 47, 54, 67, 59, 22, 3]
  owner := [(1, 0), (2, 0), (0, 0), (2, 23), (1, 23), (0, 23), (2, 1), (2, 2), (0, 7), (0, 8), (1, 1), (0, 1), (1, 8), (0, 2), (1, 9), (2, 3), (1, 18), (1, 19), (1, 5), (0, 14), (0, 13), (1, 4), (2, 22), (2, 11), (1, 6), (2, 12), (0, 6), (1, 7), (0, 15), (2, 10), (2, 4), (0, 12), (0, 9), (2, 16), (0, 10), (2, 17), (1, 22), (1, 13), (2, 14), (2, 13), (1, 12), (2, 15), (1, 14), (0, 3), (1, 17), (0, 11), (0, 18), (2, 18), (0, 17), (1, 3), (1, 15), (1, 16), (0, 19), (0, 16), (2, 19), (2, 5), (0, 5), (0, 4), (1, 21), (2, 21), (1, 11), (2, 8), (2, 7), (2, 9), (1, 10), (1, 20), (1, 2), (2, 20), (0, 22), (0, 20), (2, 6), (0, 21)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_odd_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_odd_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t4_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t4_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1234_t4_odd_tables.fibre fourInv_u1234_t4_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t4_odd_tables fourInv_u1234_t4_odd_cert fourInv_u1234_t4_odd_d0 fourInv_u1234_t4_odd_d1 fourInv_u1234_t4_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_even_tables : LayerEdgeTables 2 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  inverseTwist := #v[⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨13, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨12, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨15, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨14, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨9, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨8, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨11, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨7, by decide⟩, ⟨10, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_even_cert : SexticCert where
  v0 := [0, 4, 12, 1, 9, 10, 8, 11, 6, 14, 15, 2, 3, 7, 5, 13]
  v0Inv := [0, 3, 11, 12, 1, 14, 8, 13, 6, 4, 5, 7, 2, 15, 9, 10]
  e0 := [3, 22, 10, 9, 36, 33, 34, 28, 29, 47, 14, 11, 15, 24, 26, 5]
  v1 := [0, 1, 3, 11, 15, 12, 8, 9, 13, 14, 10, 7, 4, 5, 6, 2]
  v1Inv := [0, 1, 15, 2, 12, 13, 14, 11, 6, 7, 10, 3, 5, 8, 9, 4]
  e1 := [0, 7, 16, 41, 44, 35, 32, 38, 45, 40, 30, 20, 18, 23, 12, 1]
  v2 := [0, 3, 14, 12, 13, 15, 7, 6, 4, 9, 11, 10, 2, 1, 5, 8]
  v2Inv := [0, 13, 12, 1, 8, 14, 7, 6, 15, 9, 11, 10, 3, 4, 2, 5]
  e2 := [2, 17, 43, 42, 46, 31, 27, 19, 21, 37, 39, 13, 6, 8, 25, 4]
  owner := [(1, 0), (1, 15), (2, 0), (0, 0), (2, 15), (0, 15), (2, 12), (1, 1), (2, 13), (0, 3), (0, 2), (0, 11), (1, 14), (2, 11), (0, 10), (0, 12), (1, 2), (2, 1), (1, 12), (2, 7), (1, 11), (2, 8), (0, 1), (1, 13), (0, 13), (2, 14), (0, 14), (2, 6), (0, 7), (0, 8), (1, 10), (2, 5), (1, 6), (0, 5), (0, 6), (1, 5), (0, 4), (2, 9), (1, 7), (2, 10), (1, 9), (1, 3), (2, 3), (2, 2), (1, 4), (1, 8), (2, 4), (0, 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_even_d1 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_even_d2 : List Bool := [false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t5_even_transverse :
    TransverseLayerDecomp 2 8 (by decide) (by decide) fourInv_u1234_t5_even_tables.fibre fourInv_u1234_t5_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t5_even_tables fourInv_u1234_t5_even_cert fourInv_u1234_t5_even_d0 fourInv_u1234_t5_even_d1 fourInv_u1234_t5_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]]
  twist := #v[⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  inverseTwist := #v[⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨21, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨20, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨23, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨22, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨17, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨16, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨19, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨18, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨19, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨17, by decide⟩, ⟨18, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_odd_cert : SexticCert where
  v0 := [0, 3, 1, 2, 23, 21, 20, 22, 18, 16, 17, 19, 11, 15, 12, 8, 10, 9, 13, 14, 6, 5, 7, 4]
  v0Inv := [0, 2, 3, 1, 23, 21, 20, 22, 15, 17, 16, 12, 14, 18, 19, 13, 9, 10, 8, 11, 6, 5, 7, 4]
  e0 := [2, 7, 6, 14, 70, 66, 67, 64, 57, 56, 61, 45, 44, 48, 35, 33, 37, 39, 50, 28, 23, 24, 20, 3]
  v1 := [0, 1, 20, 12, 13, 5, 4, 6, 19, 16, 8, 9, 11, 3, 7, 18, 17, 21, 22, 23, 15, 14, 10, 2]
  v1Inv := [0, 1, 23, 13, 6, 5, 7, 14, 10, 11, 22, 12, 3, 4, 21, 20, 9, 16, 15, 8, 2, 17, 18, 19]
  e1 := [0, 10, 49, 46, 25, 18, 19, 29, 58, 36, 32, 38, 16, 15, 31, 60, 62, 69, 71, 55, 53, 42, 13, 1]
  v2 := [0, 8, 11, 10, 18, 19, 23, 20, 16, 5, 1, 9, 17, 4, 12, 14, 22, 3, 2, 6, 7, 15, 13, 21]
  v2Inv := [0, 10, 18, 17, 13, 9, 19, 20, 1, 11, 3, 2, 14, 22, 15, 21, 8, 12, 4, 5, 7, 23, 16, 6]
  e2 := [4, 34, 41, 43, 63, 65, 68, 59, 26, 8, 9, 40, 22, 21, 47, 54, 17, 11, 12, 27, 30, 51, 52, 5]
  owner := [(1, 0), (1, 23), (0, 0), (0, 23), (2, 0), (2, 23), (0, 2), (0, 1), (2, 9), (2, 10), (1, 1), (2, 17), (2, 18), (1, 22), (0, 3), (1, 13), (1, 12), (2, 16), (1, 5), (1, 6), (0, 22), (2, 13), (2, 12), (0, 20), (0, 21), (1, 4), (2, 8), (2, 19), (0, 19), (1, 7), (2, 20), (1, 14), (1, 10), (0, 15), (2, 1), (0, 14), (1, 9), (0, 16), (1, 11), (0, 17), (2, 11), (2, 2), (1, 21), (2, 3), (0, 12), (0, 11), (1, 3), (2, 14), (0, 13), (1, 2), (0, 18), (2, 21), (2, 22), (1, 20), (2, 15), (1, 19), (0, 9), (0, 8), (1, 8), (2, 7), (1, 15), (0, 10), (1, 16), (2, 4), (0, 7), (2, 5), (0, 5), (0, 6), (2, 6), (1, 17), (0, 4), (1, 18)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_odd_d0 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_odd_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1234_t5_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1234_t5_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1234_t5_odd_tables.fibre fourInv_u1234_t5_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1234_t5_odd_tables fourInv_u1234_t5_odd_cert fourInv_u1234_t5_odd_d0 fourInv_u1234_t5_odd_d1 fourInv_u1234_t5_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_even_tables : LayerEdgeTables 4 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨24, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨25, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨26, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨27, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨28, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨29, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨30, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨31, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨24, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨22, by decide⟩), (⟨17, by decide⟩, ⟨25, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨26, by decide⟩), (⟨19, by decide⟩, ⟨20, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨19, by decide⟩, ⟨27, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨28, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨29, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨30, by decide⟩), (⟨23, by decide⟩, ⟨31, by decide⟩), (⟨24, by decide⟩, ⟨25, by decide⟩), (⟨24, by decide⟩, ⟨26, by decide⟩), (⟨24, by decide⟩, ⟨28, by decide⟩), (⟨24, by decide⟩, ⟨31, by decide⟩), (⟨25, by decide⟩, ⟨27, by decide⟩), (⟨25, by decide⟩, ⟨29, by decide⟩), (⟨25, by decide⟩, ⟨30, by decide⟩), (⟨26, by decide⟩, ⟨27, by decide⟩), (⟨26, by decide⟩, ⟨29, by decide⟩), (⟨26, by decide⟩, ⟨30, by decide⟩), (⟨27, by decide⟩, ⟨28, by decide⟩), (⟨27, by decide⟩, ⟨31, by decide⟩), (⟨28, by decide⟩, ⟨29, by decide⟩), (⟨28, by decide⟩, ⟨30, by decide⟩), (⟨29, by decide⟩, ⟨31, by decide⟩), (⟨30, by decide⟩, ⟨31, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_even_cert : SexticCert where
  v0 := [0, 8, 9, 13, 10, 14, 15, 11, 19, 17, 21, 18, 26, 29, 28, 30, 31, 27, 25, 1, 6, 7, 5, 2, 3, 4, 12, 20, 22, 23, 16, 24]
  v0Inv := [0, 19, 23, 24, 25, 22, 20, 21, 1, 2, 4, 7, 26, 3, 5, 6, 30, 9, 11, 8, 27, 10, 28, 29, 31, 18, 12, 17, 14, 13, 15, 16]
  e0 := [4, 32, 38, 42, 43, 53, 46, 47, 61, 62, 66, 68, 88, 92, 93, 95, 91, 84, 10, 8, 27, 24, 12, 11, 16, 22, 50, 73, 77, 59, 60, 5]
  v1 := [0, 2, 26, 30, 22, 14, 6, 4, 5, 29, 25, 17, 16, 18, 10, 11, 9, 1, 3, 27, 28, 24, 31, 23, 19, 20, 21, 13, 12, 8, 15, 7]
  v1Inv := [0, 17, 1, 18, 7, 8, 6, 31, 29, 16, 14, 15, 28, 27, 5, 30, 12, 11, 13, 24, 25, 26, 4, 23, 21, 10, 2, 19, 20, 9, 3, 22]
  e1 := [1, 15, 89, 78, 54, 28, 21, 20, 26, 85, 64, 56, 57, 44, 41, 37, 9, 6, 19, 90, 82, 83, 79, 70, 69, 72, 52, 48, 34, 35, 30, 3]
  v2 := [0, 1, 5, 13, 15, 23, 21, 29, 31, 7, 3, 11, 12, 14, 9, 17, 22, 18, 19, 27, 26, 24, 25, 30, 6, 2, 10, 8, 16, 20, 28, 4]
  v2Inv := [0, 1, 25, 10, 31, 2, 24, 9, 27, 14, 26, 11, 12, 3, 13, 4, 28, 15, 17, 18, 29, 6, 16, 5, 21, 22, 20, 19, 30, 7, 23, 8]
  e2 := [0, 7, 25, 51, 55, 75, 76, 94, 31, 17, 18, 45, 49, 39, 40, 63, 67, 65, 71, 87, 81, 80, 86, 29, 13, 14, 33, 36, 58, 74, 23, 2]
  owner := [(2, 0), (1, 0), (2, 31), (1, 31), (0, 0), (0, 31), (1, 17), (2, 1), (0, 19), (1, 16), (0, 18), (0, 23), (0, 22), (2, 24), (2, 25), (1, 1), (0, 24), (2, 9), (2, 10), (1, 18), (1, 7), (1, 6), (0, 25), (2, 30), (0, 21), (2, 2), (1, 8), (0, 20), (1, 5), (2, 23), (1, 30), (2, 8), (0, 1), (2, 26), (1, 28), (1, 29), (2, 27), (1, 15), (0, 2), (2, 13), (2, 14), (1, 14), (0, 3), (0, 4), (1, 13), (2, 11), (0, 6), (0, 7), (1, 27), (2, 12), (0, 26), (2, 3), (1, 26), (0, 5), (1, 4), (2, 4), (1, 11), (1, 12), (2, 28), (0, 29), (0, 30), (0, 8), (0, 9), (2, 15), (1, 10), (2, 17), (0, 10), (2, 16), (0, 11), (1, 24), (1, 23), (2, 18), (1, 25), (0, 27), (2, 29), (2, 5), (2, 6), (0, 28), (1, 3), (1, 22), (2, 21), (2, 20), (1, 20), (1, 21), (0, 17), (1, 9), (2, 22), (2, 19), (0, 12), (1, 2), (1, 19), (0, 16), (0, 13), (0, 14), (2, 7), (0, 15)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_even_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_even_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t0_even_transverse :
    TransverseLayerDecomp 4 8 (by decide) (by decide) fourInv_u1247_t0_even_tables.fibre fourInv_u1247_t0_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t0_even_tables fourInv_u1247_t0_even_cert fourInv_u1247_t0_even_d0 fourInv_u1247_t0_even_d1 fourInv_u1247_t0_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨16, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨17, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨18, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨19, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨20, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨21, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨22, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨23, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨23, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨20, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_odd_cert : SexticCert where
  v0 := [0, 1, 5, 4, 3, 2, 18, 21, 23, 19, 11, 10, 14, 12, 13, 15, 7, 6, 22, 20, 16, 17, 9, 8]
  v0Inv := [0, 1, 5, 4, 3, 2, 17, 16, 23, 22, 11, 10, 13, 14, 12, 15, 20, 21, 6, 9, 19, 7, 18, 8]
  e0 := [0, 7, 20, 16, 11, 15, 64, 70, 67, 47, 41, 43, 49, 48, 51, 30, 27, 29, 69, 58, 56, 40, 32, 4]
  v1 := [0, 4, 12, 20, 21, 5, 13, 9, 14, 22, 17, 1, 6, 2, 10, 18, 19, 3, 11, 15, 8, 16, 23, 7]
  v1Inv := [0, 11, 13, 17, 1, 5, 12, 23, 20, 7, 14, 18, 2, 6, 8, 19, 21, 10, 15, 16, 3, 4, 9, 22]
  e1 := [2, 22, 50, 68, 26, 25, 38, 39, 54, 62, 10, 8, 13, 14, 44, 63, 19, 18, 46, 35, 36, 59, 31, 3]
  v2 := [0, 2, 5, 7, 3, 1, 9, 11, 12, 8, 10, 13, 21, 17, 19, 20, 4, 6, 14, 15, 23, 22, 18, 16]
  v2Inv := [0, 5, 1, 4, 16, 2, 17, 3, 9, 6, 10, 7, 8, 11, 18, 19, 23, 13, 22, 14, 15, 12, 21, 20]
  e2 := [1, 12, 24, 17, 6, 9, 37, 45, 34, 33, 42, 52, 61, 60, 66, 23, 21, 28, 53, 55, 71, 65, 57, 5]
  owner := [(0, 0), (2, 0), (1, 0), (1, 23), (0, 23), (2, 23), (2, 4), (0, 1), (1, 11), (2, 5), (1, 10), (0, 4), (2, 1), (1, 12), (1, 13), (0, 5), (0, 3), (2, 3), (1, 17), (1, 16), (0, 2), (2, 16), (1, 1), (2, 15), (2, 2), (1, 5), (1, 4), (0, 16), (2, 17), (0, 17), (0, 15), (1, 22), (0, 22), (2, 9), (2, 8), (1, 19), (1, 20), (2, 6), (1, 6), (1, 7), (0, 21), (0, 10), (2, 10), (0, 11), (1, 14), (2, 7), (1, 18), (0, 9), (0, 13), (0, 12), (1, 2), (0, 14), (2, 11), (2, 18), (1, 8), (2, 19), (0, 20), (2, 22), (0, 19), (1, 21), (2, 13), (2, 12), (1, 9), (1, 15), (0, 6), (2, 21), (2, 14), (0, 8), (1, 3), (0, 18), (0, 7), (2, 20)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_odd_d0 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_odd_d1 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t0_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t0_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1247_t0_odd_tables.fibre fourInv_u1247_t0_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t0_odd_tables fourInv_u1247_t0_odd_cert fourInv_u1247_t0_odd_d0 fourInv_u1247_t0_odd_d1 fourInv_u1247_t0_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_even_tables : LayerEdgeTables 2 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  inverseTwist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨8, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨10, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨12, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨14, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_even_cert : SexticCert where
  v0 := [0, 8, 10, 14, 7, 15, 11, 12, 5, 13, 4, 3, 2, 6, 1, 9]
  v0Inv := [0, 14, 12, 11, 10, 8, 13, 4, 1, 15, 2, 6, 7, 9, 3, 5]
  e0 := [4, 33, 41, 30, 31, 43, 42, 25, 26, 23, 16, 11, 13, 8, 10, 5]
  v1 := [0, 1, 3, 10, 2, 11, 9, 8, 15, 13, 12, 14, 6, 7, 5, 4]
  v1Inv := [0, 1, 4, 2, 15, 14, 12, 13, 7, 6, 3, 5, 10, 9, 11, 8]
  e1 := [0, 6, 18, 14, 15, 36, 32, 35, 46, 44, 45, 28, 27, 24, 20, 2]
  v2 := [0, 2, 5, 1, 8, 12, 4, 6, 15, 14, 9, 13, 10, 11, 3, 7]
  v2Inv := [0, 3, 1, 14, 6, 2, 7, 15, 4, 10, 12, 13, 5, 11, 9, 8]
  e2 := [1, 12, 7, 9, 34, 22, 21, 29, 47, 38, 37, 40, 39, 19, 17, 3]
  owner := [(1, 0), (2, 0), (1, 15), (2, 15), (0, 0), (0, 15), (1, 1), (2, 2), (0, 13), (2, 3), (0, 14), (0, 11), (2, 1), (0, 12), (1, 3), (1, 4), (0, 10), (2, 14), (1, 2), (2, 13), (1, 14), (2, 6), (2, 5), (0, 9), (1, 13), (0, 7), (0, 8), (1, 12), (1, 11), (2, 7), (0, 3), (0, 4), (1, 6), (0, 1), (2, 4), (1, 7), (1, 5), (2, 10), (2, 9), (2, 12), (2, 11), (0, 2), (0, 6), (0, 5), (1, 9), (1, 10), (1, 8), (2, 8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_even_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_even_d2 : List Bool := [false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t1_even_transverse :
    TransverseLayerDecomp 2 8 (by decide) (by decide) fourInv_u1247_t1_even_tables.fibre fourInv_u1247_t1_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t1_even_tables fourInv_u1247_t1_even_cert fourInv_u1247_t1_even_d0 fourInv_u1247_t1_even_d1 fourInv_u1247_t1_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  inverseTwist := #v[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨17, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨16, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨19, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨18, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨21, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨20, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨23, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨22, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨23, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨20, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_odd_cert : SexticCert where
  v0 := [0, 2, 5, 4, 3, 18, 21, 20, 19, 23, 15, 11, 12, 14, 10, 13, 9, 1, 6, 7, 22, 17, 16, 8]
  v0Inv := [0, 17, 1, 4, 3, 2, 18, 19, 23, 16, 14, 11, 12, 15, 13, 10, 22, 21, 5, 8, 7, 6, 20, 9]
  e0 := [1, 12, 20, 16, 19, 64, 68, 66, 67, 55, 46, 45, 49, 43, 42, 38, 9, 8, 27, 31, 62, 56, 36, 4]
  v1 := [0, 4, 6, 2, 19, 11, 3, 1, 16, 18, 10, 8, 12, 13, 5, 20, 22, 23, 21, 17, 9, 14, 15, 7]
  v1Inv := [0, 7, 3, 6, 1, 14, 2, 23, 11, 20, 10, 5, 12, 13, 21, 22, 8, 19, 9, 4, 15, 18, 16, 17]
  e1 := [2, 21, 13, 15, 47, 18, 6, 10, 57, 44, 33, 34, 48, 25, 26, 69, 71, 70, 61, 40, 39, 53, 30, 3]
  v2 := [0, 1, 5, 7, 3, 2, 10, 11, 9, 8, 15, 13, 21, 4, 12, 20, 16, 23, 6, 14, 22, 18, 19, 17]
  v2Inv := [0, 1, 5, 4, 13, 2, 18, 3, 9, 8, 6, 7, 14, 11, 19, 10, 16, 23, 21, 22, 15, 12, 20, 17]
  e2 := [0, 7, 24, 17, 11, 14, 41, 37, 32, 35, 51, 52, 23, 22, 50, 58, 59, 29, 28, 54, 65, 63, 60, 5]
  owner := [(2, 0), (0, 0), (1, 0), (1, 23), (0, 23), (2, 23), (1, 6), (2, 1), (0, 17), (0, 16), (1, 7), (2, 4), (0, 1), (1, 2), (2, 5), (1, 3), (0, 3), (2, 3), (1, 5), (0, 4), (0, 2), (1, 1), (2, 13), (2, 12), (2, 2), (1, 13), (1, 14), (0, 18), (2, 18), (2, 17), (1, 22), (0, 19), (2, 8), (1, 10), (1, 11), (2, 9), (0, 22), (2, 7), (0, 15), (1, 20), (1, 19), (2, 6), (0, 14), (0, 13), (1, 9), (0, 11), (0, 10), (1, 4), (1, 12), (0, 12), (2, 14), (2, 10), (2, 11), (1, 21), (2, 19), (0, 9), (0, 21), (1, 8), (2, 15), (2, 16), (2, 22), (1, 18), (0, 20), (2, 21), (0, 5), (2, 20), (0, 7), (0, 8), (0, 6), (1, 15), (1, 17), (1, 16)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_odd_d0 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_odd_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t1_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t1_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1247_t1_odd_tables.fibre fourInv_u1247_t1_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t1_odd_tables fourInv_u1247_t1_odd_cert fourInv_u1247_t1_odd_d0 fourInv_u1247_t1_odd_d1 fourInv_u1247_t1_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_even_tables : LayerEdgeTables 2 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩]
  inverseTwist := #v[⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨11, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨15, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨13, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨7, by decide⟩, ⟨12, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_even_cert : SexticCert where
  v0 := [0, 8, 12, 7, 15, 14, 9, 13, 10, 1, 6, 2, 5, 4, 3, 11]
  v0Inv := [0, 9, 11, 14, 13, 12, 10, 3, 1, 6, 8, 15, 2, 7, 5, 4]
  e0 := [4, 34, 30, 31, 47, 38, 37, 40, 10, 8, 13, 12, 20, 16, 19, 5]
  v1 := [0, 1, 3, 7, 5, 13, 6, 4, 12, 14, 10, 8, 15, 11, 9, 2]
  v1Inv := [0, 1, 15, 2, 7, 4, 6, 3, 11, 14, 10, 13, 8, 5, 9, 12]
  e1 := [0, 6, 17, 24, 25, 28, 21, 22, 45, 41, 33, 35, 43, 36, 14, 1]
  v2 := [0, 4, 15, 13, 12, 11, 10, 2, 3, 8, 9, 1, 5, 14, 6, 7]
  v2Inv := [0, 11, 7, 8, 1, 12, 14, 15, 9, 10, 6, 5, 4, 3, 13, 2]
  e2 := [2, 23, 46, 44, 42, 39, 15, 11, 18, 32, 9, 7, 26, 29, 27, 3]
  owner := [(1, 0), (1, 15), (2, 0), (2, 15), (0, 0), (0, 15), (1, 1), (2, 11), (0, 9), (2, 10), (0, 8), (2, 7), (0, 11), (0, 10), (1, 14), (2, 6), (0, 13), (1, 2), (2, 8), (0, 14), (0, 12), (1, 6), (1, 7), (2, 1), (1, 3), (1, 4), (2, 12), (2, 14), (1, 5), (2, 13), (0, 2), (0, 3), (2, 9), (1, 10), (0, 1), (1, 11), (1, 13), (0, 6), (0, 5), (2, 5), (0, 7), (1, 9), (2, 4), (1, 12), (2, 3), (1, 8), (2, 2), (0, 4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_even_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_even_d1 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_even_d2 : List Bool := [false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t3_even_transverse :
    TransverseLayerDecomp 2 8 (by decide) (by decide) fourInv_u1247_t3_even_tables.fibre fourInv_u1247_t3_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t3_even_tables fourInv_u1247_t3_even_cert fourInv_u1247_t3_even_d0 fourInv_u1247_t3_even_d1 fourInv_u1247_t3_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_odd_tables : LayerEdgeTables 3 8 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]]
  twist := #v[⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩]
  inverseTwist := #v[⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨19, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨18, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨17, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨16, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨23, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨22, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨21, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨20, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨15, by decide⟩), (⟨8, by decide⟩, ⟨16, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨14, by decide⟩), (⟨9, by decide⟩, ⟨17, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨13, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨18, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨19, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨20, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨21, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨22, by decide⟩), (⟨15, by decide⟩, ⟨23, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨23, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨21, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨19, by decide⟩, ⟨20, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_odd_cert : SexticCert where
  v0 := [0, 2, 10, 18, 16, 20, 7, 15, 8, 12, 13, 21, 23, 4, 6, 14, 22, 5, 1, 3, 11, 9, 17, 19]
  v0Inv := [0, 18, 1, 19, 13, 17, 14, 6, 8, 21, 2, 20, 9, 10, 15, 7, 4, 22, 3, 23, 5, 11, 16, 12]
  e0 := [1, 14, 44, 57, 58, 31, 30, 35, 34, 48, 52, 70, 23, 21, 28, 54, 26, 7, 6, 18, 37, 40, 60, 5]
  v1 := [0, 1, 6, 7, 5, 2, 17, 21, 18, 22, 20, 19, 11, 12, 4, 3, 16, 23, 15, 14, 10, 13, 9, 8]
  v1Inv := [0, 1, 5, 15, 14, 4, 2, 3, 23, 22, 20, 12, 13, 21, 19, 18, 16, 6, 8, 11, 10, 7, 9, 17]
  e1 := [0, 8, 27, 24, 12, 15, 61, 64, 65, 69, 66, 47, 45, 22, 16, 19, 59, 55, 53, 43, 42, 38, 32, 4]
  v2 := [0, 4, 5, 13, 15, 11, 10, 8, 16, 17, 22, 23, 19, 18, 1, 9, 14, 12, 20, 21, 6, 2, 3, 7]
  v2Inv := [0, 14, 21, 22, 1, 2, 20, 23, 7, 15, 6, 5, 17, 3, 16, 4, 8, 9, 13, 12, 18, 19, 10, 11]
  e2 := [2, 20, 25, 51, 46, 41, 33, 36, 56, 62, 71, 67, 63, 10, 9, 39, 49, 50, 68, 29, 13, 11, 17, 3]
  owner := [(1, 0), (0, 0), (2, 0), (2, 23), (1, 23), (0, 23), (0, 18), (0, 17), (1, 1), (2, 14), (2, 13), (2, 21), (1, 4), (2, 20), (0, 1), (1, 5), (1, 14), (2, 22), (0, 19), (1, 15), (2, 1), (0, 13), (1, 13), (0, 12), (1, 3), (2, 2), (0, 16), (1, 2), (0, 14), (2, 19), (0, 6), (0, 5), (1, 22), (2, 6), (0, 8), (0, 7), (2, 7), (0, 20), (1, 21), (2, 15), (0, 21), (2, 5), (1, 20), (1, 19), (0, 2), (1, 12), (2, 4), (1, 11), (0, 9), (2, 16), (2, 17), (2, 3), (0, 10), (1, 18), (0, 15), (1, 17), (2, 8), (0, 3), (0, 4), (1, 16), (0, 22), (1, 6), (2, 9), (2, 12), (1, 7), (1, 8), (1, 10), (2, 11), (2, 18), (1, 9), (0, 11), (2, 10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_odd_d0 : List Bool := [true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_odd_d1 : List Bool := [false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1247_t3_odd_d2 : List Bool := [true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1247_t3_odd_transverse :
    TransverseLayerDecomp 3 8 (by decide) (by decide) fourInv_u1247_t3_odd_tables.fibre fourInv_u1247_t3_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1247_t3_odd_tables fourInv_u1247_t3_odd_cert fourInv_u1247_t3_odd_d0 fourInv_u1247_t3_odd_d1 fourInv_u1247_t3_odd_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_even_tables : LayerEdgeTables 4 16 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨10, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨15, by decide⟩], #v[⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨0, by decide⟩], #v[⟨8, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩], #v[⟨11, by decide⟩, ⟨8, by decide⟩, ⟨14, by decide⟩, ⟨2, by decide⟩], #v[⟨10, by decide⟩, ⟨9, by decide⟩, ⟨15, by decide⟩, ⟨3, by decide⟩], #v[⟨13, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩], #v[⟨12, by decide⟩, ⟨15, by decide⟩, ⟨9, by decide⟩, ⟨5, by decide⟩], #v[⟨15, by decide⟩, ⟨12, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩], #v[⟨14, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨16, by decide⟩), (⟨0, by decide⟩, ⟨48, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨17, by decide⟩), (⟨1, by decide⟩, ⟨49, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨18, by decide⟩), (⟨2, by decide⟩, ⟨50, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨19, by decide⟩), (⟨3, by decide⟩, ⟨51, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨20, by decide⟩), (⟨4, by decide⟩, ⟨52, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨21, by decide⟩), (⟨5, by decide⟩, ⟨53, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨22, by decide⟩), (⟨6, by decide⟩, ⟨54, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨23, by decide⟩), (⟨7, by decide⟩, ⟨55, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨24, by decide⟩), (⟨8, by decide⟩, ⟨56, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨25, by decide⟩), (⟨9, by decide⟩, ⟨57, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨26, by decide⟩), (⟨10, by decide⟩, ⟨58, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨27, by decide⟩), (⟨11, by decide⟩, ⟨59, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨28, by decide⟩), (⟨12, by decide⟩, ⟨60, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨29, by decide⟩), (⟨13, by decide⟩, ⟨61, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨30, by decide⟩), (⟨14, by decide⟩, ⟨62, by decide⟩), (⟨15, by decide⟩, ⟨31, by decide⟩), (⟨15, by decide⟩, ⟨63, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨24, by decide⟩), (⟨16, by decide⟩, ⟨32, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨25, by decide⟩), (⟨17, by decide⟩, ⟨33, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨26, by decide⟩), (⟨18, by decide⟩, ⟨34, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨19, by decide⟩, ⟨27, by decide⟩), (⟨19, by decide⟩, ⟨35, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨28, by decide⟩), (⟨20, by decide⟩, ⟨36, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨29, by decide⟩), (⟨21, by decide⟩, ⟨37, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨30, by decide⟩), (⟨22, by decide⟩, ⟨38, by decide⟩), (⟨23, by decide⟩, ⟨31, by decide⟩), (⟨23, by decide⟩, ⟨39, by decide⟩), (⟨24, by decide⟩, ⟨25, by decide⟩), (⟨24, by decide⟩, ⟨26, by decide⟩), (⟨24, by decide⟩, ⟨28, by decide⟩), (⟨24, by decide⟩, ⟨40, by decide⟩), (⟨25, by decide⟩, ⟨27, by decide⟩), (⟨25, by decide⟩, ⟨29, by decide⟩), (⟨25, by decide⟩, ⟨41, by decide⟩), (⟨26, by decide⟩, ⟨27, by decide⟩), (⟨26, by decide⟩, ⟨30, by decide⟩), (⟨26, by decide⟩, ⟨42, by decide⟩), (⟨27, by decide⟩, ⟨31, by decide⟩), (⟨27, by decide⟩, ⟨43, by decide⟩), (⟨28, by decide⟩, ⟨29, by decide⟩), (⟨28, by decide⟩, ⟨30, by decide⟩), (⟨28, by decide⟩, ⟨44, by decide⟩), (⟨29, by decide⟩, ⟨31, by decide⟩), (⟨29, by decide⟩, ⟨45, by decide⟩), (⟨30, by decide⟩, ⟨31, by decide⟩), (⟨30, by decide⟩, ⟨46, by decide⟩), (⟨31, by decide⟩, ⟨47, by decide⟩), (⟨32, by decide⟩, ⟨33, by decide⟩), (⟨32, by decide⟩, ⟨34, by decide⟩), (⟨32, by decide⟩, ⟨36, by decide⟩), (⟨32, by decide⟩, ⟨40, by decide⟩), (⟨32, by decide⟩, ⟨48, by decide⟩), (⟨33, by decide⟩, ⟨35, by decide⟩), (⟨33, by decide⟩, ⟨37, by decide⟩), (⟨33, by decide⟩, ⟨41, by decide⟩), (⟨33, by decide⟩, ⟨49, by decide⟩), (⟨34, by decide⟩, ⟨35, by decide⟩), (⟨34, by decide⟩, ⟨38, by decide⟩), (⟨34, by decide⟩, ⟨42, by decide⟩), (⟨34, by decide⟩, ⟨50, by decide⟩), (⟨35, by decide⟩, ⟨39, by decide⟩), (⟨35, by decide⟩, ⟨43, by decide⟩), (⟨35, by decide⟩, ⟨51, by decide⟩), (⟨36, by decide⟩, ⟨37, by decide⟩), (⟨36, by decide⟩, ⟨38, by decide⟩), (⟨36, by decide⟩, ⟨44, by decide⟩), (⟨36, by decide⟩, ⟨52, by decide⟩), (⟨37, by decide⟩, ⟨39, by decide⟩), (⟨37, by decide⟩, ⟨45, by decide⟩), (⟨37, by decide⟩, ⟨53, by decide⟩), (⟨38, by decide⟩, ⟨39, by decide⟩), (⟨38, by decide⟩, ⟨46, by decide⟩), (⟨38, by decide⟩, ⟨54, by decide⟩), (⟨39, by decide⟩, ⟨47, by decide⟩), (⟨39, by decide⟩, ⟨55, by decide⟩), (⟨40, by decide⟩, ⟨41, by decide⟩), (⟨40, by decide⟩, ⟨42, by decide⟩), (⟨40, by decide⟩, ⟨44, by decide⟩), (⟨40, by decide⟩, ⟨56, by decide⟩), (⟨41, by decide⟩, ⟨43, by decide⟩), (⟨41, by decide⟩, ⟨45, by decide⟩), (⟨41, by decide⟩, ⟨57, by decide⟩), (⟨42, by decide⟩, ⟨43, by decide⟩), (⟨42, by decide⟩, ⟨46, by decide⟩), (⟨42, by decide⟩, ⟨58, by decide⟩), (⟨43, by decide⟩, ⟨47, by decide⟩), (⟨43, by decide⟩, ⟨59, by decide⟩), (⟨44, by decide⟩, ⟨45, by decide⟩), (⟨44, by decide⟩, ⟨46, by decide⟩), (⟨44, by decide⟩, ⟨60, by decide⟩), (⟨45, by decide⟩, ⟨47, by decide⟩), (⟨45, by decide⟩, ⟨61, by decide⟩), (⟨46, by decide⟩, ⟨47, by decide⟩), (⟨46, by decide⟩, ⟨62, by decide⟩), (⟨47, by decide⟩, ⟨63, by decide⟩), (⟨48, by decide⟩, ⟨49, by decide⟩), (⟨48, by decide⟩, ⟨50, by decide⟩), (⟨48, by decide⟩, ⟨52, by decide⟩), (⟨48, by decide⟩, ⟨56, by decide⟩), (⟨49, by decide⟩, ⟨51, by decide⟩), (⟨49, by decide⟩, ⟨53, by decide⟩), (⟨49, by decide⟩, ⟨57, by decide⟩), (⟨50, by decide⟩, ⟨51, by decide⟩), (⟨50, by decide⟩, ⟨54, by decide⟩), (⟨50, by decide⟩, ⟨58, by decide⟩), (⟨51, by decide⟩, ⟨55, by decide⟩), (⟨51, by decide⟩, ⟨59, by decide⟩), (⟨52, by decide⟩, ⟨53, by decide⟩), (⟨52, by decide⟩, ⟨54, by decide⟩), (⟨52, by decide⟩, ⟨60, by decide⟩), (⟨53, by decide⟩, ⟨55, by decide⟩), (⟨53, by decide⟩, ⟨61, by decide⟩), (⟨54, by decide⟩, ⟨55, by decide⟩), (⟨54, by decide⟩, ⟨62, by decide⟩), (⟨55, by decide⟩, ⟨63, by decide⟩), (⟨56, by decide⟩, ⟨57, by decide⟩), (⟨56, by decide⟩, ⟨58, by decide⟩), (⟨56, by decide⟩, ⟨60, by decide⟩), (⟨57, by decide⟩, ⟨59, by decide⟩), (⟨57, by decide⟩, ⟨61, by decide⟩), (⟨58, by decide⟩, ⟨59, by decide⟩), (⟨58, by decide⟩, ⟨62, by decide⟩), (⟨59, by decide⟩, ⟨63, by decide⟩), (⟨60, by decide⟩, ⟨61, by decide⟩), (⟨60, by decide⟩, ⟨62, by decide⟩), (⟨61, by decide⟩, ⟨63, by decide⟩), (⟨62, by decide⟩, ⟨63, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_even_cert : SexticCert where
  v0 := [0, 1, 3, 7, 23, 19, 35, 51, 59, 57, 49, 53, 55, 54, 62, 63, 61, 13, 15, 11, 9, 25, 17, 16, 20, 36, 52, 4, 5, 21, 29, 31, 27, 43, 47, 39, 37, 33, 41, 45, 44, 60, 12, 14, 6, 2, 18, 22, 38, 46, 42, 34, 32, 48, 50, 58, 10, 26, 30, 28, 24, 40, 56, 8]
  v0Inv := [0, 1, 45, 2, 27, 28, 44, 3, 63, 20, 56, 19, 42, 17, 43, 18, 23, 22, 46, 5, 24, 29, 47, 4, 60, 21, 57, 32, 59, 30, 58, 31, 52, 37, 51, 6, 25, 36, 48, 35, 61, 38, 50, 33, 40, 39, 49, 34, 53, 10, 54, 7, 26, 11, 13, 12, 62, 9, 55, 8, 41, 16, 14, 15]
  e0 := [0, 6, 16, 34, 77, 79, 127, 171, 183, 166, 165, 175, 177, 178, 191, 190, 58, 56, 49, 41, 43, 71, 64, 66, 83, 131, 24, 20, 27, 85, 107, 102, 103, 150, 138, 132, 118, 119, 145, 152, 154, 55, 53, 30, 12, 14, 74, 89, 136, 148, 123, 113, 116, 161, 169, 48, 47, 100, 105, 94, 95, 143, 40, 3]
  v1 := [0, 2, 50, 34, 18, 16, 24, 8, 9, 1, 49, 48, 52, 54, 38, 39, 35, 43, 42, 26, 27, 25, 29, 13, 5, 53, 61, 60, 62, 46, 30, 31, 23, 21, 20, 22, 6, 7, 15, 14, 10, 11, 59, 58, 56, 57, 41, 40, 32, 33, 17, 19, 3, 51, 55, 63, 47, 45, 37, 36, 44, 28, 12, 4]
  v1Inv := [0, 9, 1, 52, 63, 24, 36, 37, 7, 8, 40, 41, 62, 23, 39, 38, 5, 50, 4, 51, 34, 33, 35, 32, 6, 21, 19, 20, 61, 22, 30, 31, 48, 49, 3, 16, 59, 58, 14, 15, 47, 46, 18, 17, 60, 57, 29, 56, 11, 10, 2, 53, 12, 25, 13, 54, 44, 45, 43, 42, 27, 26, 28, 55]
  e1 := [1, 15, 124, 76, 65, 67, 39, 36, 8, 10, 160, 162, 173, 137, 135, 125, 126, 147, 101, 99, 96, 97, 57, 26, 28, 176, 188, 189, 158, 110, 109, 90, 84, 80, 81, 31, 29, 33, 59, 46, 45, 51, 185, 181, 180, 146, 140, 115, 112, 72, 69, 18, 19, 170, 179, 159, 155, 133, 128, 130, 106, 54, 22, 2]
  v2 := [0, 16, 32, 36, 38, 34, 35, 33, 49, 51, 50, 54, 6, 4, 20, 28, 29, 45, 61, 57, 9, 13, 12, 8, 10, 2, 3, 11, 27, 19, 18, 26, 24, 25, 41, 43, 59, 63, 15, 31, 47, 46, 44, 40, 42, 58, 62, 14, 30, 22, 23, 39, 55, 7, 5, 1, 17, 21, 37, 53, 52, 60, 56, 48]
  v2Inv := [0, 55, 25, 26, 13, 54, 12, 53, 23, 20, 24, 27, 22, 21, 47, 38, 1, 56, 30, 29, 14, 57, 49, 50, 32, 33, 31, 28, 15, 16, 48, 39, 2, 7, 5, 6, 3, 58, 4, 51, 43, 34, 44, 35, 42, 17, 41, 40, 63, 8, 10, 9, 60, 59, 11, 52, 62, 19, 45, 36, 61, 18, 46, 37]
  e2 := [4, 68, 114, 129, 122, 121, 117, 120, 164, 167, 168, 32, 21, 23, 82, 104, 108, 156, 184, 44, 42, 52, 38, 37, 13, 11, 17, 50, 78, 73, 75, 93, 92, 98, 144, 151, 187, 63, 62, 111, 157, 153, 142, 141, 149, 186, 61, 60, 88, 87, 91, 139, 35, 25, 7, 9, 70, 86, 134, 172, 174, 182, 163, 5]
  owner := [(0, 0), (1, 0), (1, 63), (0, 63), (2, 0), (2, 63), (0, 1), (2, 54), (1, 8), (2, 55), (1, 9), (2, 25), (0, 44), (2, 24), (0, 45), (1, 1), (0, 2), (2, 26), (1, 51), (1, 52), (0, 27), (2, 12), (1, 62), (2, 13), (0, 26), (2, 53), (1, 23), (0, 28), (1, 24), (1, 36), (0, 43), (1, 35), (2, 11), (1, 37), (0, 3), (2, 52), (1, 7), (2, 23), (2, 22), (1, 6), (0, 62), (0, 19), (2, 20), (0, 20), (2, 19), (1, 40), (1, 39), (0, 56), (0, 55), (0, 18), (2, 27), (1, 41), (2, 21), (0, 42), (1, 61), (0, 41), (0, 17), (1, 22), (0, 16), (1, 38), (2, 47), (2, 46), (2, 38), (2, 37), (0, 22), (1, 4), (0, 23), (1, 5), (2, 1), (1, 50), (2, 56), (0, 21), (1, 49), (2, 29), (0, 46), (2, 30), (1, 3), (0, 4), (2, 28), (0, 5), (1, 33), (1, 34), (2, 14), (0, 24), (1, 32), (0, 29), (2, 57), (2, 49), (2, 48), (0, 47), (1, 31), (2, 50), (2, 32), (2, 31), (0, 59), (0, 60), (1, 20), (1, 21), (2, 33), (1, 19), (0, 57), (1, 18), (0, 31), (0, 32), (2, 15), (0, 58), (1, 60), (0, 30), (2, 16), (1, 30), (1, 29), (2, 39), (1, 48), (0, 51), (2, 2), (1, 47), (0, 52), (2, 6), (0, 36), (0, 37), (2, 7), (2, 5), (2, 4), (0, 50), (1, 2), (1, 15), (1, 16), (0, 6), (1, 58), (2, 3), (1, 59), (0, 25), (0, 35), (1, 57), (2, 58), (1, 14), (0, 48), (1, 13), (0, 34), (2, 51), (1, 46), (2, 43), (2, 42), (0, 61), (2, 34), (0, 38), (1, 45), (1, 17), (0, 49), (2, 44), (0, 33), (2, 35), (0, 39), (2, 41), (0, 40), (1, 56), (2, 17), (2, 40), (1, 28), (1, 55), (1, 10), (0, 53), (1, 11), (2, 62), (2, 8), (0, 10), (0, 9), (2, 9), (2, 10), (0, 54), (1, 53), (0, 7), (2, 59), (1, 12), (2, 60), (0, 11), (1, 25), (0, 12), (0, 13), (1, 54), (1, 44), (1, 43), (2, 61), (0, 8), (2, 18), (1, 42), (2, 45), (2, 36), (1, 26), (1, 27), (0, 15), (0, 14)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_even_d0 : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_even_d1 : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_even_d2 : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1248_t0_even_transverse :
    TransverseLayerDecomp 4 16 (by decide) (by decide) fourInv_u1248_t0_even_tables.fibre fourInv_u1248_t0_even_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1248_t0_even_tables fourInv_u1248_t0_even_cert fourInv_u1248_t0_even_d0 fourInv_u1248_t0_even_d1 fourInv_u1248_t0_even_d2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_odd_tables : LayerEdgeTables 3 16 where
  horizontal := #v[#v[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩], #v[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩], #v[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨10, by decide⟩], #v[⟨2, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩], #v[⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩], #v[⟨4, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩], #v[⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩], #v[⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨15, by decide⟩], #v[⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨0, by decide⟩], #v[⟨8, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩], #v[⟨11, by decide⟩, ⟨8, by decide⟩, ⟨14, by decide⟩, ⟨2, by decide⟩], #v[⟨10, by decide⟩, ⟨9, by decide⟩, ⟨15, by decide⟩, ⟨3, by decide⟩], #v[⟨13, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩], #v[⟨12, by decide⟩, ⟨15, by decide⟩, ⟨9, by decide⟩, ⟨5, by decide⟩], #v[⟨15, by decide⟩, ⟨12, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩], #v[⟨14, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩]]
  twist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  inverseTwist := #v[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  ends := #v[(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨16, by decide⟩), (⟨0, by decide⟩, ⟨32, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨17, by decide⟩), (⟨1, by decide⟩, ⟨33, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨18, by decide⟩), (⟨2, by decide⟩, ⟨34, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩), (⟨3, by decide⟩, ⟨19, by decide⟩), (⟨3, by decide⟩, ⟨35, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨12, by decide⟩), (⟨4, by decide⟩, ⟨20, by decide⟩), (⟨4, by decide⟩, ⟨36, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨13, by decide⟩), (⟨5, by decide⟩, ⟨21, by decide⟩), (⟨5, by decide⟩, ⟨37, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨14, by decide⟩), (⟨6, by decide⟩, ⟨22, by decide⟩), (⟨6, by decide⟩, ⟨38, by decide⟩), (⟨7, by decide⟩, ⟨15, by decide⟩), (⟨7, by decide⟩, ⟨23, by decide⟩), (⟨7, by decide⟩, ⟨39, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨12, by decide⟩), (⟨8, by decide⟩, ⟨24, by decide⟩), (⟨8, by decide⟩, ⟨40, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩), (⟨9, by decide⟩, ⟨13, by decide⟩), (⟨9, by decide⟩, ⟨25, by decide⟩), (⟨9, by decide⟩, ⟨41, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨14, by decide⟩), (⟨10, by decide⟩, ⟨26, by decide⟩), (⟨10, by decide⟩, ⟨42, by decide⟩), (⟨11, by decide⟩, ⟨15, by decide⟩), (⟨11, by decide⟩, ⟨27, by decide⟩), (⟨11, by decide⟩, ⟨43, by decide⟩), (⟨12, by decide⟩, ⟨13, by decide⟩), (⟨12, by decide⟩, ⟨14, by decide⟩), (⟨12, by decide⟩, ⟨28, by decide⟩), (⟨12, by decide⟩, ⟨44, by decide⟩), (⟨13, by decide⟩, ⟨15, by decide⟩), (⟨13, by decide⟩, ⟨29, by decide⟩), (⟨13, by decide⟩, ⟨45, by decide⟩), (⟨14, by decide⟩, ⟨15, by decide⟩), (⟨14, by decide⟩, ⟨30, by decide⟩), (⟨14, by decide⟩, ⟨46, by decide⟩), (⟨15, by decide⟩, ⟨31, by decide⟩), (⟨15, by decide⟩, ⟨47, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩), (⟨16, by decide⟩, ⟨18, by decide⟩), (⟨16, by decide⟩, ⟨20, by decide⟩), (⟨16, by decide⟩, ⟨24, by decide⟩), (⟨16, by decide⟩, ⟨32, by decide⟩), (⟨17, by decide⟩, ⟨19, by decide⟩), (⟨17, by decide⟩, ⟨21, by decide⟩), (⟨17, by decide⟩, ⟨25, by decide⟩), (⟨17, by decide⟩, ⟨33, by decide⟩), (⟨18, by decide⟩, ⟨19, by decide⟩), (⟨18, by decide⟩, ⟨22, by decide⟩), (⟨18, by decide⟩, ⟨26, by decide⟩), (⟨18, by decide⟩, ⟨34, by decide⟩), (⟨19, by decide⟩, ⟨23, by decide⟩), (⟨19, by decide⟩, ⟨27, by decide⟩), (⟨19, by decide⟩, ⟨35, by decide⟩), (⟨20, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨22, by decide⟩), (⟨20, by decide⟩, ⟨28, by decide⟩), (⟨20, by decide⟩, ⟨36, by decide⟩), (⟨21, by decide⟩, ⟨23, by decide⟩), (⟨21, by decide⟩, ⟨29, by decide⟩), (⟨21, by decide⟩, ⟨37, by decide⟩), (⟨22, by decide⟩, ⟨23, by decide⟩), (⟨22, by decide⟩, ⟨30, by decide⟩), (⟨22, by decide⟩, ⟨38, by decide⟩), (⟨23, by decide⟩, ⟨31, by decide⟩), (⟨23, by decide⟩, ⟨39, by decide⟩), (⟨24, by decide⟩, ⟨25, by decide⟩), (⟨24, by decide⟩, ⟨26, by decide⟩), (⟨24, by decide⟩, ⟨28, by decide⟩), (⟨24, by decide⟩, ⟨40, by decide⟩), (⟨25, by decide⟩, ⟨27, by decide⟩), (⟨25, by decide⟩, ⟨29, by decide⟩), (⟨25, by decide⟩, ⟨41, by decide⟩), (⟨26, by decide⟩, ⟨27, by decide⟩), (⟨26, by decide⟩, ⟨30, by decide⟩), (⟨26, by decide⟩, ⟨42, by decide⟩), (⟨27, by decide⟩, ⟨31, by decide⟩), (⟨27, by decide⟩, ⟨43, by decide⟩), (⟨28, by decide⟩, ⟨29, by decide⟩), (⟨28, by decide⟩, ⟨30, by decide⟩), (⟨28, by decide⟩, ⟨44, by decide⟩), (⟨29, by decide⟩, ⟨31, by decide⟩), (⟨29, by decide⟩, ⟨45, by decide⟩), (⟨30, by decide⟩, ⟨31, by decide⟩), (⟨30, by decide⟩, ⟨46, by decide⟩), (⟨31, by decide⟩, ⟨47, by decide⟩), (⟨32, by decide⟩, ⟨33, by decide⟩), (⟨32, by decide⟩, ⟨34, by decide⟩), (⟨32, by decide⟩, ⟨36, by decide⟩), (⟨32, by decide⟩, ⟨40, by decide⟩), (⟨33, by decide⟩, ⟨35, by decide⟩), (⟨33, by decide⟩, ⟨37, by decide⟩), (⟨33, by decide⟩, ⟨41, by decide⟩), (⟨34, by decide⟩, ⟨35, by decide⟩), (⟨34, by decide⟩, ⟨38, by decide⟩), (⟨34, by decide⟩, ⟨42, by decide⟩), (⟨35, by decide⟩, ⟨39, by decide⟩), (⟨35, by decide⟩, ⟨43, by decide⟩), (⟨36, by decide⟩, ⟨37, by decide⟩), (⟨36, by decide⟩, ⟨38, by decide⟩), (⟨36, by decide⟩, ⟨44, by decide⟩), (⟨37, by decide⟩, ⟨39, by decide⟩), (⟨37, by decide⟩, ⟨45, by decide⟩), (⟨38, by decide⟩, ⟨39, by decide⟩), (⟨38, by decide⟩, ⟨46, by decide⟩), (⟨39, by decide⟩, ⟨47, by decide⟩), (⟨40, by decide⟩, ⟨41, by decide⟩), (⟨40, by decide⟩, ⟨42, by decide⟩), (⟨40, by decide⟩, ⟨44, by decide⟩), (⟨41, by decide⟩, ⟨43, by decide⟩), (⟨41, by decide⟩, ⟨45, by decide⟩), (⟨42, by decide⟩, ⟨43, by decide⟩), (⟨42, by decide⟩, ⟨46, by decide⟩), (⟨43, by decide⟩, ⟨47, by decide⟩), (⟨44, by decide⟩, ⟨45, by decide⟩), (⟨44, by decide⟩, ⟨46, by decide⟩), (⟨45, by decide⟩, ⟨47, by decide⟩), (⟨46, by decide⟩, ⟨47, by decide⟩)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_odd_cert : SexticCert where
  v0 := [0, 1, 5, 37, 21, 23, 31, 15, 13, 45, 29, 25, 9, 11, 3, 35, 34, 32, 33, 41, 40, 44, 28, 12, 4, 36, 38, 22, 20, 16, 17, 19, 18, 2, 6, 7, 39, 47, 46, 30, 14, 10, 42, 43, 27, 26, 24, 8]
  v0Inv := [0, 1, 33, 14, 24, 2, 34, 35, 47, 12, 41, 13, 23, 8, 40, 7, 29, 30, 32, 31, 28, 4, 27, 5, 46, 11, 45, 44, 22, 10, 39, 6, 17, 18, 16, 15, 25, 3, 26, 36, 20, 19, 42, 43, 21, 9, 38, 37]
  e0 := [0, 7, 28, 86, 84, 90, 62, 56, 58, 108, 97, 43, 41, 17, 19, 119, 113, 112, 118, 132, 134, 106, 54, 22, 24, 125, 89, 81, 66, 64, 69, 73, 14, 12, 29, 35, 131, 143, 110, 60, 46, 48, 137, 103, 99, 93, 39, 3]
  v1 := [0, 16, 18, 34, 2, 3, 19, 35, 39, 38, 6, 4, 20, 21, 29, 31, 27, 25, 41, 43, 11, 10, 26, 42, 46, 44, 45, 47, 15, 14, 12, 13, 5, 7, 23, 22, 30, 28, 24, 40, 8, 9, 1, 17, 33, 37, 36, 32]
  v1Inv := [0, 42, 4, 5, 11, 32, 10, 33, 40, 41, 21, 20, 30, 31, 29, 28, 1, 43, 2, 6, 12, 13, 35, 34, 38, 17, 22, 16, 37, 14, 36, 15, 47, 44, 3, 7, 46, 45, 9, 8, 39, 18, 23, 19, 25, 26, 24, 27]
  e1 := [4, 65, 76, 15, 11, 18, 79, 122, 129, 32, 21, 23, 80, 85, 107, 102, 96, 98, 135, 51, 45, 47, 101, 138, 141, 140, 142, 63, 59, 53, 52, 26, 25, 34, 87, 88, 105, 94, 95, 40, 36, 8, 9, 72, 117, 124, 114, 5]
  v2 := [0, 2, 10, 8, 12, 44, 36, 20, 28, 29, 13, 9, 41, 45, 37, 39, 23, 19, 27, 11, 15, 7, 3, 1, 33, 35, 43, 47, 31, 30, 26, 18, 22, 6, 14, 46, 38, 34, 42, 40, 32, 16, 24, 25, 17, 21, 5, 4]
  v2Inv := [0, 23, 1, 22, 47, 46, 33, 21, 3, 11, 2, 19, 4, 10, 34, 20, 41, 44, 31, 17, 7, 45, 32, 16, 42, 43, 30, 18, 8, 9, 29, 28, 40, 24, 37, 25, 6, 14, 36, 15, 39, 12, 38, 26, 5, 13, 35, 27]
  e2 := [1, 13, 37, 38, 55, 126, 83, 82, 104, 57, 42, 44, 136, 128, 127, 91, 77, 78, 50, 49, 33, 16, 6, 10, 116, 123, 139, 111, 109, 100, 75, 74, 31, 30, 61, 130, 120, 121, 133, 115, 68, 67, 92, 71, 70, 27, 20, 2]
  owner := [(0, 0), (2, 0), (2, 47), (0, 47), (1, 0), (1, 47), (2, 22), (0, 1), (1, 41), (1, 42), (2, 23), (1, 4), (0, 33), (2, 1), (0, 32), (1, 3), (2, 21), (0, 13), (1, 5), (0, 14), (2, 46), (1, 10), (0, 23), (1, 11), (0, 24), (1, 32), (1, 31), (2, 45), (0, 2), (0, 34), (2, 33), (2, 32), (1, 9), (2, 20), (1, 33), (0, 35), (1, 40), (2, 2), (2, 3), (0, 46), (1, 39), (0, 12), (2, 10), (0, 11), (2, 11), (1, 20), (0, 40), (1, 21), (0, 41), (2, 19), (2, 18), (1, 19), (1, 30), (1, 29), (0, 22), (2, 4), (0, 7), (2, 9), (0, 8), (1, 28), (0, 39), (2, 34), (0, 6), (1, 27), (0, 29), (1, 1), (0, 28), (2, 41), (2, 40), (0, 30), (2, 44), (2, 43), (1, 43), (0, 31), (2, 31), (2, 30), (1, 2), (2, 16), (2, 17), (1, 6), (1, 12), (0, 27), (2, 7), (2, 6), (0, 4), (1, 13), (0, 3), (1, 34), (1, 35), (0, 26), (0, 5), (2, 15), (2, 42), (0, 45), (1, 37), (1, 38), (1, 16), (0, 10), (1, 17), (0, 44), (2, 29), (1, 22), (1, 15), (0, 43), (2, 8), (1, 36), (0, 21), (1, 14), (0, 9), (2, 28), (0, 38), (2, 27), (0, 17), (0, 16), (1, 46), (2, 39), (2, 24), (1, 44), (0, 18), (0, 15), (2, 36), (2, 37), (1, 7), (2, 25), (1, 45), (0, 25), (2, 5), (2, 14), (2, 13), (1, 8), (2, 35), (0, 36), (0, 19), (2, 38), (0, 20), (1, 18), (2, 12), (0, 42), (1, 23), (2, 26), (1, 25), (1, 24), (1, 26), (0, 37)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_odd_d0 : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_odd_d1 : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fourInv_u1248_t0_odd_d2 : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem fourInv_u1248_t0_odd_transverse :
    TransverseLayerDecomp 3 16 (by decide) (by decide) fourInv_u1248_t0_odd_tables.fibre fourInv_u1248_t0_odd_tables.twist.get :=
  checkTransverseLayer_sound (by decide) (by decide) fourInv_u1248_t0_odd_tables fourInv_u1248_t0_odd_cert fourInv_u1248_t0_odd_d0 fourInv_u1248_t0_odd_d1 fourInv_u1248_t0_odd_d2 (by decide)

end AlspachSixReg
