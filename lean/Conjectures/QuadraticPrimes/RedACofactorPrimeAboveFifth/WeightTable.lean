import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Atlas5
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment000
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment001
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment010
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment011
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment020
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment021
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment030
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment031
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment040
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment041
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment050
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment051
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment100
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment101
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment110
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment111
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment120
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment121
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment130
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment131
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment140
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment141
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment150
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Moment151
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualProfiles
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights0
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights1
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights10
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights11
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights12
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights13
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights14
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights15
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights16
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights17
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights18
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights19
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights2
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights20
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights21
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights3
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights4
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights5
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights6
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights7
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights8
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Weights9

/- Coverage of the required weights and correctness of both moment tables. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze
namespace Bolt

def deck0 : Rack :=
  (Rack.node ⟨26,1,1,0⟩ tile26d1u10 (Rack.node ⟨26,1,0,4⟩ tile26d1u04 (Rack.node ⟨26,1,0,2⟩ tile26d1u02 (Rack.node ⟨26,1,0,1⟩ tile26d1u01 (Rack.node ⟨26,1,0,0⟩ tile26d1u00 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,0,3⟩ tile26d1u03 Rack.empty Rack.empty)) (Rack.node ⟨26,1,0,7⟩ tile26d1u07 (Rack.node ⟨26,1,0,6⟩ tile26d1u06 (Rack.node ⟨26,1,0,5⟩ tile26d1u05 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,0,8⟩ tile26d1u08 Rack.empty Rack.empty))) (Rack.node ⟨26,1,1,5⟩ tile26d1u15 (Rack.node ⟨26,1,1,3⟩ tile26d1u13 (Rack.node ⟨26,1,1,2⟩ tile26d1u12 (Rack.node ⟨26,1,1,1⟩ tile26d1u11 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,1,4⟩ tile26d1u14 Rack.empty Rack.empty)) (Rack.node ⟨26,1,2,0⟩ tile26d1u20 (Rack.node ⟨26,1,1,7⟩ tile26d1u17 (Rack.node ⟨26,1,1,6⟩ tile26d1u16 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,2,1⟩ tile26d1u21 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck0_ok : deck0.ok :=
  (Rack.node_ok tile26d1u10_ok (Rack.node_ok tile26d1u04_ok (Rack.node_ok tile26d1u02_ok (Rack.node_ok tile26d1u01_ok (Rack.node_ok tile26d1u00_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u03_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d1u07_ok (Rack.node_ok tile26d1u06_ok (Rack.node_ok tile26d1u05_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u08_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile26d1u15_ok (Rack.node_ok tile26d1u13_ok (Rack.node_ok tile26d1u12_ok (Rack.node_ok tile26d1u11_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u14_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d1u20_ok (Rack.node_ok tile26d1u17_ok (Rack.node_ok tile26d1u16_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u21_ok Rack.empty_ok Rack.empty_ok))))

def deck1 : Rack :=
  (Rack.node ⟨26,1,3,5⟩ tile26d1u35 (Rack.node ⟨26,1,3,0⟩ tile26d1u30 (Rack.node ⟨26,1,2,5⟩ tile26d1u25 (Rack.node ⟨26,1,2,4⟩ tile26d1u24 (Rack.node ⟨26,1,2,3⟩ tile26d1u23 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,2,6⟩ tile26d1u26 Rack.empty Rack.empty)) (Rack.node ⟨26,1,3,3⟩ tile26d1u33 (Rack.node ⟨26,1,3,2⟩ tile26d1u32 (Rack.node ⟨26,1,3,1⟩ tile26d1u31 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,3,4⟩ tile26d1u34 Rack.empty Rack.empty))) (Rack.node ⟨26,1,4,4⟩ tile26d1u44 (Rack.node ⟨26,1,4,2⟩ tile26d1u42 (Rack.node ⟨26,1,4,1⟩ tile26d1u41 (Rack.node ⟨26,1,4,0⟩ tile26d1u40 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,4,3⟩ tile26d1u43 Rack.empty Rack.empty)) (Rack.node ⟨26,1,5,2⟩ tile26d1u52 (Rack.node ⟨26,1,5,1⟩ tile26d1u51 (Rack.node ⟨26,1,5,0⟩ tile26d1u50 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,5,3⟩ tile26d1u53 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck1_ok : deck1.ok :=
  (Rack.node_ok tile26d1u35_ok (Rack.node_ok tile26d1u30_ok (Rack.node_ok tile26d1u25_ok (Rack.node_ok tile26d1u24_ok (Rack.node_ok tile26d1u23_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u26_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d1u33_ok (Rack.node_ok tile26d1u32_ok (Rack.node_ok tile26d1u31_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u34_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile26d1u44_ok (Rack.node_ok tile26d1u42_ok (Rack.node_ok tile26d1u41_ok (Rack.node_ok tile26d1u40_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u43_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d1u52_ok (Rack.node_ok tile26d1u51_ok (Rack.node_ok tile26d1u50_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u53_ok Rack.empty_ok Rack.empty_ok))))

def deck2 : Rack :=
  (Rack.node ⟨26,1,2,2⟩ tile26d1u22 deck0 deck1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck2_ok : deck2.ok :=
  (Rack.node_ok tile26d1u22_ok deck0_ok deck1_ok)

def deck3 : Rack :=
  (Rack.node ⟨26,2,1,0⟩ tile26d2u10 (Rack.node ⟨26,1,8,0⟩ tile26d1u80 (Rack.node ⟨26,1,7,0⟩ tile26d1u70 (Rack.node ⟨26,1,6,2⟩ tile26d1u62 (Rack.node ⟨26,1,6,1⟩ tile26d1u61 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,1,7,1⟩ tile26d1u71 Rack.empty Rack.empty)) (Rack.node ⟨26,2,0,3⟩ tile26d2u03 (Rack.node ⟨26,2,0,2⟩ tile26d2u02 (Rack.node ⟨26,2,0,1⟩ tile26d2u01 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,2,0,4⟩ tile26d2u04 Rack.empty Rack.empty))) (Rack.node ⟨26,2,2,1⟩ tile26d2u21 (Rack.node ⟨26,2,1,3⟩ tile26d2u13 (Rack.node ⟨26,2,1,2⟩ tile26d2u12 (Rack.node ⟨26,2,1,1⟩ tile26d2u11 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,2,2,0⟩ tile26d2u20 Rack.empty Rack.empty)) (Rack.node ⟨26,2,3,1⟩ tile26d2u31 (Rack.node ⟨26,2,3,0⟩ tile26d2u30 (Rack.node ⟨26,2,2,2⟩ tile26d2u22 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,2,4,0⟩ tile26d2u40 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck3_ok : deck3.ok :=
  (Rack.node_ok tile26d2u10_ok (Rack.node_ok tile26d1u80_ok (Rack.node_ok tile26d1u70_ok (Rack.node_ok tile26d1u62_ok (Rack.node_ok tile26d1u61_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d1u71_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d2u03_ok (Rack.node_ok tile26d2u02_ok (Rack.node_ok tile26d2u01_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d2u04_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile26d2u21_ok (Rack.node_ok tile26d2u13_ok (Rack.node_ok tile26d2u12_ok (Rack.node_ok tile26d2u11_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d2u20_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d2u31_ok (Rack.node_ok tile26d2u30_ok (Rack.node_ok tile26d2u22_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d2u40_ok Rack.empty_ok Rack.empty_ok))))

def deck4 : Rack :=
  (Rack.node ⟨26,4,1,0⟩ tile26d4u10 (Rack.node ⟨26,3,1,2⟩ tile26d3u12 (Rack.node ⟨26,3,1,0⟩ tile26d3u10 (Rack.node ⟨26,3,0,3⟩ tile26d3u03 (Rack.node ⟨26,3,0,2⟩ tile26d3u02 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,3,1,1⟩ tile26d3u11 Rack.empty Rack.empty)) (Rack.node ⟨26,3,3,0⟩ tile26d3u30 (Rack.node ⟨26,3,2,1⟩ tile26d3u21 (Rack.node ⟨26,3,2,0⟩ tile26d3u20 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,4,0,1⟩ tile26d4u01 Rack.empty Rack.empty))) (Rack.node ⟨26,10,0,1⟩ tile26d10u01 (Rack.node ⟨26,8,0,1⟩ tile26d8u01 (Rack.node ⟨26,6,1,0⟩ tile26d6u10 (Rack.node ⟨26,6,0,1⟩ tile26d6u01 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨26,8,1,0⟩ tile26d8u10 Rack.empty Rack.empty)) (Rack.node ⟨26,12,1,0⟩ tile26d12u10 (Rack.node ⟨26,12,0,1⟩ tile26d12u01 (Rack.node ⟨26,10,1,0⟩ tile26d10u10 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,0,0⟩ tile27d1u00 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck4_ok : deck4.ok :=
  (Rack.node_ok tile26d4u10_ok (Rack.node_ok tile26d3u12_ok (Rack.node_ok tile26d3u10_ok (Rack.node_ok tile26d3u03_ok (Rack.node_ok tile26d3u02_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d3u11_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d3u30_ok (Rack.node_ok tile26d3u21_ok (Rack.node_ok tile26d3u20_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d4u01_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile26d10u01_ok (Rack.node_ok tile26d8u01_ok (Rack.node_ok tile26d6u10_ok (Rack.node_ok tile26d6u01_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile26d8u10_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile26d12u10_ok (Rack.node_ok tile26d12u01_ok (Rack.node_ok tile26d10u10_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u00_ok Rack.empty_ok Rack.empty_ok))))

def deck5 : Rack :=
  (Rack.node ⟨26,3,0,1⟩ tile26d3u01 deck3 deck4)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck5_ok : deck5.ok :=
  (Rack.node_ok tile26d3u01_ok deck3_ok deck4_ok)

def deck6 : Rack :=
  (Rack.node ⟨26,1,6,0⟩ tile26d1u60 deck2 deck5)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck6_ok : deck6.ok :=
  (Rack.node_ok tile26d1u60_ok deck2_ok deck5_ok)

def deck7 : Rack :=
  (Rack.node ⟨27,1,1,2⟩ tile27d1u12 (Rack.node ⟨27,1,0,6⟩ tile27d1u06 (Rack.node ⟨27,1,0,4⟩ tile27d1u04 (Rack.node ⟨27,1,0,3⟩ tile27d1u03 (Rack.node ⟨27,1,0,2⟩ tile27d1u02 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,0,5⟩ tile27d1u05 Rack.empty Rack.empty)) (Rack.node ⟨27,1,1,0⟩ tile27d1u10 (Rack.node ⟨27,1,0,8⟩ tile27d1u08 (Rack.node ⟨27,1,0,7⟩ tile27d1u07 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,1,1⟩ tile27d1u11 Rack.empty Rack.empty))) (Rack.node ⟨27,1,1,7⟩ tile27d1u17 (Rack.node ⟨27,1,1,5⟩ tile27d1u15 (Rack.node ⟨27,1,1,4⟩ tile27d1u14 (Rack.node ⟨27,1,1,3⟩ tile27d1u13 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,1,6⟩ tile27d1u16 Rack.empty Rack.empty)) (Rack.node ⟨27,1,2,2⟩ tile27d1u22 (Rack.node ⟨27,1,2,1⟩ tile27d1u21 (Rack.node ⟨27,1,2,0⟩ tile27d1u20 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,2,3⟩ tile27d1u23 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck7_ok : deck7.ok :=
  (Rack.node_ok tile27d1u12_ok (Rack.node_ok tile27d1u06_ok (Rack.node_ok tile27d1u04_ok (Rack.node_ok tile27d1u03_ok (Rack.node_ok tile27d1u02_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u05_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d1u10_ok (Rack.node_ok tile27d1u08_ok (Rack.node_ok tile27d1u07_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u11_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile27d1u17_ok (Rack.node_ok tile27d1u15_ok (Rack.node_ok tile27d1u14_ok (Rack.node_ok tile27d1u13_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u16_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d1u22_ok (Rack.node_ok tile27d1u21_ok (Rack.node_ok tile27d1u20_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u23_ok Rack.empty_ok Rack.empty_ok))))

def deck8 : Rack :=
  (Rack.node ⟨27,1,4,1⟩ tile27d1u41 (Rack.node ⟨27,1,3,2⟩ tile27d1u32 (Rack.node ⟨27,1,3,0⟩ tile27d1u30 (Rack.node ⟨27,1,2,6⟩ tile27d1u26 (Rack.node ⟨27,1,2,5⟩ tile27d1u25 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,3,1⟩ tile27d1u31 Rack.empty Rack.empty)) (Rack.node ⟨27,1,3,5⟩ tile27d1u35 (Rack.node ⟨27,1,3,4⟩ tile27d1u34 (Rack.node ⟨27,1,3,3⟩ tile27d1u33 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,4,0⟩ tile27d1u40 Rack.empty Rack.empty))) (Rack.node ⟨27,1,5,1⟩ tile27d1u51 (Rack.node ⟨27,1,4,4⟩ tile27d1u44 (Rack.node ⟨27,1,4,3⟩ tile27d1u43 (Rack.node ⟨27,1,4,2⟩ tile27d1u42 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,5,0⟩ tile27d1u50 Rack.empty Rack.empty)) (Rack.node ⟨27,1,6,0⟩ tile27d1u60 (Rack.node ⟨27,1,5,3⟩ tile27d1u53 (Rack.node ⟨27,1,5,2⟩ tile27d1u52 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,1,6,1⟩ tile27d1u61 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck8_ok : deck8.ok :=
  (Rack.node_ok tile27d1u41_ok (Rack.node_ok tile27d1u32_ok (Rack.node_ok tile27d1u30_ok (Rack.node_ok tile27d1u26_ok (Rack.node_ok tile27d1u25_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u31_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d1u35_ok (Rack.node_ok tile27d1u34_ok (Rack.node_ok tile27d1u33_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u40_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile27d1u51_ok (Rack.node_ok tile27d1u44_ok (Rack.node_ok tile27d1u43_ok (Rack.node_ok tile27d1u42_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u50_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d1u60_ok (Rack.node_ok tile27d1u53_ok (Rack.node_ok tile27d1u52_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d1u61_ok Rack.empty_ok Rack.empty_ok))))

def deck9 : Rack :=
  (Rack.node ⟨27,1,2,4⟩ tile27d1u24 deck7 deck8)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck9_ok : deck9.ok :=
  (Rack.node_ok tile27d1u24_ok deck7_ok deck8_ok)

def deck10 : Rack :=
  (Rack.node ⟨27,2,1,2⟩ tile27d2u12 (Rack.node ⟨27,2,0,2⟩ tile27d2u02 (Rack.node ⟨27,1,8,0⟩ tile27d1u80 (Rack.node ⟨27,1,7,1⟩ tile27d1u71 (Rack.node ⟨27,1,7,0⟩ tile27d1u70 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,2,0,1⟩ tile27d2u01 Rack.empty Rack.empty)) (Rack.node ⟨27,2,1,0⟩ tile27d2u10 (Rack.node ⟨27,2,0,4⟩ tile27d2u04 (Rack.node ⟨27,2,0,3⟩ tile27d2u03 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,2,1,1⟩ tile27d2u11 Rack.empty Rack.empty))) (Rack.node ⟨27,2,3,0⟩ tile27d2u30 (Rack.node ⟨27,2,2,1⟩ tile27d2u21 (Rack.node ⟨27,2,2,0⟩ tile27d2u20 (Rack.node ⟨27,2,1,3⟩ tile27d2u13 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,2,2,2⟩ tile27d2u22 Rack.empty Rack.empty)) (Rack.node ⟨27,3,0,1⟩ tile27d3u01 (Rack.node ⟨27,2,4,0⟩ tile27d2u40 (Rack.node ⟨27,2,3,1⟩ tile27d2u31 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,3,0,2⟩ tile27d3u02 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck10_ok : deck10.ok :=
  (Rack.node_ok tile27d2u12_ok (Rack.node_ok tile27d2u02_ok (Rack.node_ok tile27d1u80_ok (Rack.node_ok tile27d1u71_ok (Rack.node_ok tile27d1u70_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d2u01_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d2u10_ok (Rack.node_ok tile27d2u04_ok (Rack.node_ok tile27d2u03_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d2u11_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile27d2u30_ok (Rack.node_ok tile27d2u21_ok (Rack.node_ok tile27d2u20_ok (Rack.node_ok tile27d2u13_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d2u22_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d3u01_ok (Rack.node_ok tile27d2u40_ok (Rack.node_ok tile27d2u31_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d3u02_ok Rack.empty_ok Rack.empty_ok))))

def deck11 : Rack :=
  (Rack.node ⟨27,8,1,0⟩ tile27d8u10 (Rack.node ⟨27,3,2,1⟩ tile27d3u21 (Rack.node ⟨27,3,1,2⟩ tile27d3u12 (Rack.node ⟨27,3,1,1⟩ tile27d3u11 (Rack.node ⟨27,3,1,0⟩ tile27d3u10 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,3,2,0⟩ tile27d3u20 Rack.empty Rack.empty)) (Rack.node ⟨27,4,1,0⟩ tile27d4u10 (Rack.node ⟨27,4,0,1⟩ tile27d4u01 (Rack.node ⟨27,3,3,0⟩ tile27d3u30 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,8,0,1⟩ tile27d8u01 Rack.empty Rack.empty))) (Rack.node ⟨28,1,0,0⟩ tile28d1u00 (Rack.node ⟨27,12,0,1⟩ tile27d12u01 (Rack.node ⟨27,10,1,0⟩ tile27d10u10 (Rack.node ⟨27,10,0,1⟩ tile27d10u01 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨27,12,1,0⟩ tile27d12u10 Rack.empty Rack.empty)) (Rack.node ⟨28,1,0,2⟩ tile28d1u02 (Rack.node ⟨28,1,0,1⟩ tile28d1u01 Rack.empty Rack.empty) (Rack.node ⟨28,1,0,3⟩ tile28d1u03 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck11_ok : deck11.ok :=
  (Rack.node_ok tile27d8u10_ok (Rack.node_ok tile27d3u21_ok (Rack.node_ok tile27d3u12_ok (Rack.node_ok tile27d3u11_ok (Rack.node_ok tile27d3u10_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d3u20_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile27d4u10_ok (Rack.node_ok tile27d4u01_ok (Rack.node_ok tile27d3u30_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d8u01_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile28d1u00_ok (Rack.node_ok tile27d12u01_ok (Rack.node_ok tile27d10u10_ok (Rack.node_ok tile27d10u01_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile27d12u10_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d1u02_ok (Rack.node_ok tile28d1u01_ok Rack.empty_ok Rack.empty_ok) (Rack.node_ok tile28d1u03_ok Rack.empty_ok Rack.empty_ok))))

def deck12 : Rack :=
  (Rack.node ⟨27,3,0,3⟩ tile27d3u03 deck10 deck11)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck12_ok : deck12.ok :=
  (Rack.node_ok tile27d3u03_ok deck10_ok deck11_ok)

def deck13 : Rack :=
  (Rack.node ⟨27,1,6,2⟩ tile27d1u62 deck9 deck12)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck13_ok : deck13.ok :=
  (Rack.node_ok tile27d1u62_ok deck9_ok deck12_ok)

def deck14 : Rack :=
  (Rack.node ⟨27,1,0,1⟩ tile27d1u01 deck6 deck13)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck14_ok : deck14.ok :=
  (Rack.node_ok tile27d1u01_ok deck6_ok deck13_ok)

def deck15 : Rack :=
  (Rack.node ⟨28,1,1,5⟩ tile28d1u15 (Rack.node ⟨28,1,1,0⟩ tile28d1u10 (Rack.node ⟨28,1,0,7⟩ tile28d1u07 (Rack.node ⟨28,1,0,6⟩ tile28d1u06 (Rack.node ⟨28,1,0,5⟩ tile28d1u05 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,0,8⟩ tile28d1u08 Rack.empty Rack.empty)) (Rack.node ⟨28,1,1,3⟩ tile28d1u13 (Rack.node ⟨28,1,1,2⟩ tile28d1u12 (Rack.node ⟨28,1,1,1⟩ tile28d1u11 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,1,4⟩ tile28d1u14 Rack.empty Rack.empty))) (Rack.node ⟨28,1,2,2⟩ tile28d1u22 (Rack.node ⟨28,1,2,0⟩ tile28d1u20 (Rack.node ⟨28,1,1,7⟩ tile28d1u17 (Rack.node ⟨28,1,1,6⟩ tile28d1u16 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,2,1⟩ tile28d1u21 Rack.empty Rack.empty)) (Rack.node ⟨28,1,2,5⟩ tile28d1u25 (Rack.node ⟨28,1,2,4⟩ tile28d1u24 (Rack.node ⟨28,1,2,3⟩ tile28d1u23 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,2,6⟩ tile28d1u26 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck15_ok : deck15.ok :=
  (Rack.node_ok tile28d1u15_ok (Rack.node_ok tile28d1u10_ok (Rack.node_ok tile28d1u07_ok (Rack.node_ok tile28d1u06_ok (Rack.node_ok tile28d1u05_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u08_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d1u13_ok (Rack.node_ok tile28d1u12_ok (Rack.node_ok tile28d1u11_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u14_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile28d1u22_ok (Rack.node_ok tile28d1u20_ok (Rack.node_ok tile28d1u17_ok (Rack.node_ok tile28d1u16_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u21_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d1u25_ok (Rack.node_ok tile28d1u24_ok (Rack.node_ok tile28d1u23_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u26_ok Rack.empty_ok Rack.empty_ok))))

def deck16 : Rack :=
  (Rack.node ⟨28,1,4,4⟩ tile28d1u44 (Rack.node ⟨28,1,3,5⟩ tile28d1u35 (Rack.node ⟨28,1,3,3⟩ tile28d1u33 (Rack.node ⟨28,1,3,2⟩ tile28d1u32 (Rack.node ⟨28,1,3,1⟩ tile28d1u31 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,3,4⟩ tile28d1u34 Rack.empty Rack.empty)) (Rack.node ⟨28,1,4,2⟩ tile28d1u42 (Rack.node ⟨28,1,4,1⟩ tile28d1u41 (Rack.node ⟨28,1,4,0⟩ tile28d1u40 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,4,3⟩ tile28d1u43 Rack.empty Rack.empty))) (Rack.node ⟨28,1,6,0⟩ tile28d1u60 (Rack.node ⟨28,1,5,2⟩ tile28d1u52 (Rack.node ⟨28,1,5,1⟩ tile28d1u51 (Rack.node ⟨28,1,5,0⟩ tile28d1u50 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,5,3⟩ tile28d1u53 Rack.empty Rack.empty)) (Rack.node ⟨28,1,7,0⟩ tile28d1u70 (Rack.node ⟨28,1,6,2⟩ tile28d1u62 (Rack.node ⟨28,1,6,1⟩ tile28d1u61 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,1,7,1⟩ tile28d1u71 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck16_ok : deck16.ok :=
  (Rack.node_ok tile28d1u44_ok (Rack.node_ok tile28d1u35_ok (Rack.node_ok tile28d1u33_ok (Rack.node_ok tile28d1u32_ok (Rack.node_ok tile28d1u31_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u34_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d1u42_ok (Rack.node_ok tile28d1u41_ok (Rack.node_ok tile28d1u40_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u43_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile28d1u60_ok (Rack.node_ok tile28d1u52_ok (Rack.node_ok tile28d1u51_ok (Rack.node_ok tile28d1u50_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u53_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d1u70_ok (Rack.node_ok tile28d1u62_ok (Rack.node_ok tile28d1u61_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d1u71_ok Rack.empty_ok Rack.empty_ok))))

def deck17 : Rack :=
  (Rack.node ⟨28,1,3,0⟩ tile28d1u30 deck15 deck16)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck17_ok : deck17.ok :=
  (Rack.node_ok tile28d1u30_ok deck15_ok deck16_ok)

def deck18 : Rack :=
  (Rack.node ⟨28,2,2,1⟩ tile28d2u21 (Rack.node ⟨28,2,1,0⟩ tile28d2u10 (Rack.node ⟨28,2,0,3⟩ tile28d2u03 (Rack.node ⟨28,2,0,2⟩ tile28d2u02 (Rack.node ⟨28,2,0,1⟩ tile28d2u01 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,2,0,4⟩ tile28d2u04 Rack.empty Rack.empty)) (Rack.node ⟨28,2,1,3⟩ tile28d2u13 (Rack.node ⟨28,2,1,2⟩ tile28d2u12 (Rack.node ⟨28,2,1,1⟩ tile28d2u11 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,2,2,0⟩ tile28d2u20 Rack.empty Rack.empty))) (Rack.node ⟨28,3,0,1⟩ tile28d3u01 (Rack.node ⟨28,2,3,1⟩ tile28d2u31 (Rack.node ⟨28,2,3,0⟩ tile28d2u30 (Rack.node ⟨28,2,2,2⟩ tile28d2u22 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,2,4,0⟩ tile28d2u40 Rack.empty Rack.empty)) (Rack.node ⟨28,3,1,0⟩ tile28d3u10 (Rack.node ⟨28,3,0,3⟩ tile28d3u03 (Rack.node ⟨28,3,0,2⟩ tile28d3u02 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,3,1,1⟩ tile28d3u11 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck18_ok : deck18.ok :=
  (Rack.node_ok tile28d2u21_ok (Rack.node_ok tile28d2u10_ok (Rack.node_ok tile28d2u03_ok (Rack.node_ok tile28d2u02_ok (Rack.node_ok tile28d2u01_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d2u04_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d2u13_ok (Rack.node_ok tile28d2u12_ok (Rack.node_ok tile28d2u11_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d2u20_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile28d3u01_ok (Rack.node_ok tile28d2u31_ok (Rack.node_ok tile28d2u30_ok (Rack.node_ok tile28d2u22_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d2u40_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d3u10_ok (Rack.node_ok tile28d3u03_ok (Rack.node_ok tile28d3u02_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d3u11_ok Rack.empty_ok Rack.empty_ok))))

def deck19 : Rack :=
  (Rack.node ⟨28,6,1,0⟩ tile28d6u10 (Rack.node ⟨28,4,0,2⟩ tile28d4u02 (Rack.node ⟨28,3,3,0⟩ tile28d3u30 (Rack.node ⟨28,3,2,1⟩ tile28d3u21 (Rack.node ⟨28,3,2,0⟩ tile28d3u20 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,4,0,1⟩ tile28d4u01 Rack.empty Rack.empty)) (Rack.node ⟨28,4,2,0⟩ tile28d4u20 (Rack.node ⟨28,4,1,1⟩ tile28d4u11 (Rack.node ⟨28,4,1,0⟩ tile28d4u10 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,6,0,1⟩ tile28d6u01 Rack.empty Rack.empty))) (Rack.node ⟨29,1,0,0⟩ tile29d1u00 (Rack.node ⟨28,10,0,1⟩ tile28d10u01 (Rack.node ⟨28,8,1,0⟩ tile28d8u10 (Rack.node ⟨28,8,0,1⟩ tile28d8u01 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨28,10,1,0⟩ tile28d10u10 Rack.empty Rack.empty)) (Rack.node ⟨29,1,0,4⟩ tile29d1u04 (Rack.node ⟨29,1,0,3⟩ tile29d1u03 (Rack.node ⟨29,1,0,2⟩ tile29d1u02 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,0,5⟩ tile29d1u05 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck19_ok : deck19.ok :=
  (Rack.node_ok tile28d6u10_ok (Rack.node_ok tile28d4u02_ok (Rack.node_ok tile28d3u30_ok (Rack.node_ok tile28d3u21_ok (Rack.node_ok tile28d3u20_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d4u01_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile28d4u20_ok (Rack.node_ok tile28d4u11_ok (Rack.node_ok tile28d4u10_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d6u01_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile29d1u00_ok (Rack.node_ok tile28d10u01_ok (Rack.node_ok tile28d8u10_ok (Rack.node_ok tile28d8u01_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile28d10u10_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d1u04_ok (Rack.node_ok tile29d1u03_ok (Rack.node_ok tile29d1u02_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u05_ok Rack.empty_ok Rack.empty_ok))))

def deck20 : Rack :=
  (Rack.node ⟨28,3,1,2⟩ tile28d3u12 deck18 deck19)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck20_ok : deck20.ok :=
  (Rack.node_ok tile28d3u12_ok deck18_ok deck19_ok)

def deck21 : Rack :=
  (Rack.node ⟨28,1,8,0⟩ tile28d1u80 deck17 deck20)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck21_ok : deck21.ok :=
  (Rack.node_ok tile28d1u80_ok deck17_ok deck20_ok)

def deck22 : Rack :=
  (Rack.node ⟨29,1,2,2⟩ tile29d1u22 (Rack.node ⟨29,1,1,4⟩ tile29d1u14 (Rack.node ⟨29,1,1,2⟩ tile29d1u12 (Rack.node ⟨29,1,1,1⟩ tile29d1u11 (Rack.node ⟨29,1,0,7⟩ tile29d1u07 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,1,3⟩ tile29d1u13 Rack.empty Rack.empty)) (Rack.node ⟨29,1,2,0⟩ tile29d1u20 (Rack.node ⟨29,1,1,6⟩ tile29d1u16 (Rack.node ⟨29,1,1,5⟩ tile29d1u15 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,2,1⟩ tile29d1u21 Rack.empty Rack.empty))) (Rack.node ⟨29,1,3,1⟩ tile29d1u31 (Rack.node ⟨29,1,2,5⟩ tile29d1u25 (Rack.node ⟨29,1,2,4⟩ tile29d1u24 (Rack.node ⟨29,1,2,3⟩ tile29d1u23 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,3,0⟩ tile29d1u30 Rack.empty Rack.empty)) (Rack.node ⟨29,1,3,4⟩ tile29d1u34 (Rack.node ⟨29,1,3,3⟩ tile29d1u33 (Rack.node ⟨29,1,3,2⟩ tile29d1u32 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,4,0⟩ tile29d1u40 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck22_ok : deck22.ok :=
  (Rack.node_ok tile29d1u22_ok (Rack.node_ok tile29d1u14_ok (Rack.node_ok tile29d1u12_ok (Rack.node_ok tile29d1u11_ok (Rack.node_ok tile29d1u07_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u13_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d1u20_ok (Rack.node_ok tile29d1u16_ok (Rack.node_ok tile29d1u15_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u21_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile29d1u31_ok (Rack.node_ok tile29d1u25_ok (Rack.node_ok tile29d1u24_ok (Rack.node_ok tile29d1u23_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u30_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d1u34_ok (Rack.node_ok tile29d1u33_ok (Rack.node_ok tile29d1u32_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u40_ok Rack.empty_ok Rack.empty_ok))))

def deck23 : Rack :=
  (Rack.node ⟨29,2,0,2⟩ tile29d2u02 (Rack.node ⟨29,1,5,2⟩ tile29d1u52 (Rack.node ⟨29,1,5,0⟩ tile29d1u50 (Rack.node ⟨29,1,4,3⟩ tile29d1u43 (Rack.node ⟨29,1,4,2⟩ tile29d1u42 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,1,5,1⟩ tile29d1u51 Rack.empty Rack.empty)) (Rack.node ⟨29,1,7,0⟩ tile29d1u70 (Rack.node ⟨29,1,6,1⟩ tile29d1u61 (Rack.node ⟨29,1,6,0⟩ tile29d1u60 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,2,0,1⟩ tile29d2u01 Rack.empty Rack.empty))) (Rack.node ⟨29,2,1,2⟩ tile29d2u12 (Rack.node ⟨29,2,1,0⟩ tile29d2u10 (Rack.node ⟨29,2,0,4⟩ tile29d2u04 (Rack.node ⟨29,2,0,3⟩ tile29d2u03 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,2,1,1⟩ tile29d2u11 Rack.empty Rack.empty)) (Rack.node ⟨29,2,2,1⟩ tile29d2u21 (Rack.node ⟨29,2,2,0⟩ tile29d2u20 (Rack.node ⟨29,2,1,3⟩ tile29d2u13 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,2,2,2⟩ tile29d2u22 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck23_ok : deck23.ok :=
  (Rack.node_ok tile29d2u02_ok (Rack.node_ok tile29d1u52_ok (Rack.node_ok tile29d1u50_ok (Rack.node_ok tile29d1u43_ok (Rack.node_ok tile29d1u42_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d1u51_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d1u70_ok (Rack.node_ok tile29d1u61_ok (Rack.node_ok tile29d1u60_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d2u01_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile29d2u12_ok (Rack.node_ok tile29d2u10_ok (Rack.node_ok tile29d2u04_ok (Rack.node_ok tile29d2u03_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d2u11_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d2u21_ok (Rack.node_ok tile29d2u20_ok (Rack.node_ok tile29d2u13_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d2u22_ok Rack.empty_ok Rack.empty_ok))))

def deck24 : Rack :=
  (Rack.node ⟨29,1,4,1⟩ tile29d1u41 deck22 deck23)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck24_ok : deck24.ok :=
  (Rack.node_ok tile29d1u41_ok deck22_ok deck23_ok)

def deck25 : Rack :=
  (Rack.node ⟨29,3,2,1⟩ tile29d3u21 (Rack.node ⟨29,3,0,3⟩ tile29d3u03 (Rack.node ⟨29,3,0,1⟩ tile29d3u01 (Rack.node ⟨29,2,4,0⟩ tile29d2u40 (Rack.node ⟨29,2,3,1⟩ tile29d2u31 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,3,0,2⟩ tile29d3u02 Rack.empty Rack.empty)) (Rack.node ⟨29,3,1,2⟩ tile29d3u12 (Rack.node ⟨29,3,1,1⟩ tile29d3u11 (Rack.node ⟨29,3,1,0⟩ tile29d3u10 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,3,2,0⟩ tile29d3u20 Rack.empty Rack.empty))) (Rack.node ⟨29,4,1,0⟩ tile29d4u10 (Rack.node ⟨29,4,0,2⟩ tile29d4u02 (Rack.node ⟨29,4,0,1⟩ tile29d4u01 (Rack.node ⟨29,3,3,0⟩ tile29d3u30 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,4,0,3⟩ tile29d4u03 Rack.empty Rack.empty)) (Rack.node ⟨29,4,2,0⟩ tile29d4u20 (Rack.node ⟨29,4,1,2⟩ tile29d4u12 (Rack.node ⟨29,4,1,1⟩ tile29d4u11 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,4,2,1⟩ tile29d4u21 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck25_ok : deck25.ok :=
  (Rack.node_ok tile29d3u21_ok (Rack.node_ok tile29d3u03_ok (Rack.node_ok tile29d3u01_ok (Rack.node_ok tile29d2u40_ok (Rack.node_ok tile29d2u31_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d3u02_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d3u12_ok (Rack.node_ok tile29d3u11_ok (Rack.node_ok tile29d3u10_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d3u20_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile29d4u10_ok (Rack.node_ok tile29d4u02_ok (Rack.node_ok tile29d4u01_ok (Rack.node_ok tile29d3u30_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d4u03_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d4u20_ok (Rack.node_ok tile29d4u12_ok (Rack.node_ok tile29d4u11_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d4u21_ok Rack.empty_ok Rack.empty_ok))))

def deck26 : Rack :=
  (Rack.node ⟨29,8,1,1⟩ tile29d8u11 (Rack.node ⟨29,6,0,2⟩ tile29d6u02 (Rack.node ⟨29,5,2,0⟩ tile29d5u20 (Rack.node ⟨29,5,1,1⟩ tile29d5u11 (Rack.node ⟨29,5,0,2⟩ tile29d5u02 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,6,0,1⟩ tile29d6u01 Rack.empty Rack.empty)) (Rack.node ⟨29,6,2,0⟩ tile29d6u20 (Rack.node ⟨29,6,1,1⟩ tile29d6u11 (Rack.node ⟨29,6,1,0⟩ tile29d6u10 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,8,0,2⟩ tile29d8u02 Rack.empty Rack.empty))) (Rack.node ⟨29,10,1,1⟩ tile29d10u11 (Rack.node ⟨29,10,0,2⟩ tile29d10u02 (Rack.node ⟨29,10,0,1⟩ tile29d10u01 (Rack.node ⟨29,8,2,0⟩ tile29d8u20 Rack.empty Rack.empty) Rack.empty) (Rack.node ⟨29,10,1,0⟩ tile29d10u10 Rack.empty Rack.empty)) (Rack.node ⟨29,12,0,1⟩ tile29d12u01 (Rack.node ⟨29,10,2,0⟩ tile29d10u20 Rack.empty Rack.empty) (Rack.node ⟨29,12,1,0⟩ tile29d12u10 Rack.empty Rack.empty))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck26_ok : deck26.ok :=
  (Rack.node_ok tile29d8u11_ok (Rack.node_ok tile29d6u02_ok (Rack.node_ok tile29d5u20_ok (Rack.node_ok tile29d5u11_ok (Rack.node_ok tile29d5u02_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d6u01_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d6u20_ok (Rack.node_ok tile29d6u11_ok (Rack.node_ok tile29d6u10_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d8u02_ok Rack.empty_ok Rack.empty_ok))) (Rack.node_ok tile29d10u11_ok (Rack.node_ok tile29d10u02_ok (Rack.node_ok tile29d10u01_ok (Rack.node_ok tile29d8u20_ok Rack.empty_ok Rack.empty_ok) Rack.empty_ok) (Rack.node_ok tile29d10u10_ok Rack.empty_ok Rack.empty_ok)) (Rack.node_ok tile29d12u01_ok (Rack.node_ok tile29d10u20_ok Rack.empty_ok Rack.empty_ok) (Rack.node_ok tile29d12u10_ok Rack.empty_ok Rack.empty_ok))))

def deck27 : Rack :=
  (Rack.node ⟨29,4,3,0⟩ tile29d4u30 deck25 deck26)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck27_ok : deck27.ok :=
  (Rack.node_ok tile29d4u30_ok deck25_ok deck26_ok)

def deck28 : Rack :=
  (Rack.node ⟨29,2,3,0⟩ tile29d2u30 deck24 deck27)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck28_ok : deck28.ok :=
  (Rack.node_ok tile29d2u30_ok deck24_ok deck27_ok)

def deck29 : Rack :=
  (Rack.node ⟨29,1,0,6⟩ tile29d1u06 deck21 deck28)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem deck29_ok : deck29.ok :=
  (Rack.node_ok tile29d1u06_ok deck21_ok deck28_ok)

def bank : Rack :=
  (Rack.node ⟨28,1,0,4⟩ tile28d1u04 deck14 deck29)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem bank_ok : bank.ok :=
  (Rack.node_ok tile28d1u04_ok deck14_ok deck29_ok)

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze
namespace Bolt

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in

theorem present : allOrders.all (stocked bank) = true := by decide +kernel

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze
namespace Bolt

def moments0 : ℕ → ℕ
  | 0 => twoPages mom000 mom001
  | 1 => twoPages mom010 mom011
  | 2 => twoPages mom020 mom021
  | 3 => twoPages mom030 mom031
  | 4 => twoPages mom040 mom041
  | 5 => twoPages mom050 mom051
  | _ => 0

def moments1 : ℕ → ℕ
  | 0 => twoPages mom100 mom101
  | 1 => twoPages mom110 mom111
  | 2 => twoPages mom120 mom121
  | 3 => twoPages mom130 mom131
  | 4 => twoPages mom140 mom141
  | 5 => twoPages mom150 mom151
  | _ => 0

def powderBook : Tables := fun d => if d then moments1 else moments0

theorem goodPowder : tables_ok powderBook := by
  intro d j hj
  cases d <;> interval_cases j
  · exact page_join false 0 mom000 mom001 mom000_ok mom001_ok
  · exact page_join false 1 mom010 mom011 mom010_ok mom011_ok
  · exact page_join false 2 mom020 mom021 mom020_ok mom021_ok
  · exact page_join false 3 mom030 mom031 mom030_ok mom031_ok
  · exact page_join false 4 mom040 mom041 mom040_ok mom041_ok
  · exact page_join false 5 mom050 mom051 mom050_ok mom051_ok
  · exact page_join true 0 mom100 mom101 mom100_ok mom101_ok
  · exact page_join true 1 mom110 mom111 mom110_ok mom111_ok
  · exact page_join true 2 mom120 mom121 mom120_ok mom121_ok
  · exact page_join true 3 mom130 mom131 mom130_ok mom131_ok
  · exact page_join true 4 mom140 mom141 mom140_ok mom141_ok
  · exact page_join true 5 mom150 mom151 mom150_ok mom151_ok

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze
namespace Bolt

open Packed.Island

def agency : Method := ⟨ledger.rates,library,powderBook,bank⟩


/- Splitting the sum at a fixed corner keeps the evaluation of one proof small. -/

lemma report_step {α : Type} {f : α → Option ℕ} (s : List α) (n : ℕ) {x y : ℕ}
    (hx : report f (s.take n) = some x) (hy : report f (s.drop n) = some y) :
    report f s = some (x+y) := by
  have h := report_append f (s.take n) (s.drop n)
  rw [List.take_append_drop,hx,hy,addOption] at h
  exact h

lemma cert_single {m : Method} {e : Order} {v : ℕ}
    (h : report (computeK m e) (corners e.r e.L) = some v) :
    cert m [e] v := by
  change addOption (report (computeK m e) (corners e.r e.L)) (some 0) = some v
  rw [h,addOption,Nat.add_zero]

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
