import Conjectures.TriangleLogSaving.Jr13.G283Jr13PacketChecks
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketRoot1129
import Conjectures.TriangleLogSaving.Jr13.G286Jr13HeavyPacketDataPart04

namespace JR13
open Finset

def fullRoot (a : ℕ) : Bool := checkPacketRoot a 0 1133

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllllll : ∀ x : Fin 1, fullRoot (0 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot0

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllllllr : ∀ x : Fin 1, fullRoot (1 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot1

theorem packedRootCheckslllllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 2) :
    fullRoot x = true := by
  by_cases cut : x < 1
  ·
    have hh := packedRootChecksllllllllll (⟨x - 0, by omega⟩ : Fin 1)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllllllr (⟨x - 1, by omega⟩ : Fin 1)
    rwa [show 1 + (x - 1) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllllrl : ∀ x : Fin 1, fullRoot (2 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot2

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllllrr : ∀ x : Fin 1, fullRoot (3 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot3

theorem packedRootChecksllllllllr (x : ℕ) (hl : 2 ≤ x) (hh : x < 4) :
    fullRoot x = true := by
  by_cases cut : x < 3
  ·
    have hh := packedRootChecksllllllllrl (⟨x - 2, by omega⟩ : Fin 1)
    rwa [show 2 + (x - 2) = x by omega] at hh
  ·
    have hh := packedRootChecksllllllllrr (⟨x - 3, by omega⟩ : Fin 1)
    rwa [show 3 + (x - 3) = x by omega] at hh

theorem packedRootChecksllllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 4) :
    fullRoot x = true := by
  by_cases cut : x < 2
  ·
    exact packedRootCheckslllllllll x hl cut
  ·
    exact packedRootChecksllllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllllrll : ∀ x : Fin 1, fullRoot (4 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot4

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllllrlr : ∀ x : Fin 1, fullRoot (5 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot5

theorem packedRootCheckslllllllrl (x : ℕ) (hl : 4 ≤ x) (hh : x < 6) :
    fullRoot x = true := by
  by_cases cut : x < 5
  ·
    have hh := packedRootCheckslllllllrll (⟨x - 4, by omega⟩ : Fin 1)
    rwa [show 4 + (x - 4) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllllrlr (⟨x - 5, by omega⟩ : Fin 1)
    rwa [show 5 + (x - 5) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllllrrl : ∀ x : Fin 1, fullRoot (6 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot6

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllllrrr : ∀ x : Fin 1, fullRoot (7 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot7

theorem packedRootCheckslllllllrr (x : ℕ) (hl : 6 ≤ x) (hh : x < 8) :
    fullRoot x = true := by
  by_cases cut : x < 7
  ·
    have hh := packedRootCheckslllllllrrl (⟨x - 6, by omega⟩ : Fin 1)
    rwa [show 6 + (x - 6) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllllrrr (⟨x - 7, by omega⟩ : Fin 1)
    rwa [show 7 + (x - 7) = x by omega] at hh

theorem packedRootCheckslllllllr (x : ℕ) (hl : 4 ≤ x) (hh : x < 8) :
    fullRoot x = true := by
  by_cases cut : x < 6
  ·
    exact packedRootCheckslllllllrl x hl cut
  ·
    exact packedRootCheckslllllllrr x (by omega) hh

theorem packedRootCheckslllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 8) :
    fullRoot x = true := by
  by_cases cut : x < 4
  ·
    exact packedRootChecksllllllll x hl cut
  ·
    exact packedRootCheckslllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrlll : ∀ x : Fin 1, fullRoot (8 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot8

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrllr : ∀ x : Fin 1, fullRoot (9 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot9

theorem packedRootChecksllllllrll (x : ℕ) (hl : 8 ≤ x) (hh : x < 10) :
    fullRoot x = true := by
  by_cases cut : x < 9
  ·
    have hh := packedRootChecksllllllrlll (⟨x - 8, by omega⟩ : Fin 1)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    have hh := packedRootChecksllllllrllr (⟨x - 9, by omega⟩ : Fin 1)
    rwa [show 9 + (x - 9) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrlrl : ∀ x : Fin 1, fullRoot (10 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot10

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrlrr : ∀ x : Fin 1, fullRoot (11 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot11

theorem packedRootChecksllllllrlr (x : ℕ) (hl : 10 ≤ x) (hh : x < 12) :
    fullRoot x = true := by
  by_cases cut : x < 11
  ·
    have hh := packedRootChecksllllllrlrl (⟨x - 10, by omega⟩ : Fin 1)
    rwa [show 10 + (x - 10) = x by omega] at hh
  ·
    have hh := packedRootChecksllllllrlrr (⟨x - 11, by omega⟩ : Fin 1)
    rwa [show 11 + (x - 11) = x by omega] at hh

theorem packedRootChecksllllllrl (x : ℕ) (hl : 8 ≤ x) (hh : x < 12) :
    fullRoot x = true := by
  by_cases cut : x < 10
  ·
    exact packedRootChecksllllllrll x hl cut
  ·
    exact packedRootChecksllllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrrll : ∀ x : Fin 1, fullRoot (12 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot12

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrrlr : ∀ x : Fin 1, fullRoot (13 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot13

theorem packedRootChecksllllllrrl (x : ℕ) (hl : 12 ≤ x) (hh : x < 14) :
    fullRoot x = true := by
  by_cases cut : x < 13
  ·
    have hh := packedRootChecksllllllrrll (⟨x - 12, by omega⟩ : Fin 1)
    rwa [show 12 + (x - 12) = x by omega] at hh
  ·
    have hh := packedRootChecksllllllrrlr (⟨x - 13, by omega⟩ : Fin 1)
    rwa [show 13 + (x - 13) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrrrl : ∀ x : Fin 1, fullRoot (14 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot14

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrrrrl : ∀ x : Fin 1, fullRoot (15 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot15

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllllrrrrr : ∀ x : Fin 1, fullRoot (16 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot16

theorem packedRootChecksllllllrrrr (x : ℕ) (hl : 15 ≤ x) (hh : x < 17) :
    fullRoot x = true := by
  by_cases cut : x < 16
  ·
    have hh := packedRootChecksllllllrrrrl (⟨x - 15, by omega⟩ : Fin 1)
    rwa [show 15 + (x - 15) = x by omega] at hh
  ·
    have hh := packedRootChecksllllllrrrrr (⟨x - 16, by omega⟩ : Fin 1)
    rwa [show 16 + (x - 16) = x by omega] at hh

theorem packedRootChecksllllllrrr (x : ℕ) (hl : 14 ≤ x) (hh : x < 17) :
    fullRoot x = true := by
  by_cases cut : x < 15
  ·
    have hh := packedRootChecksllllllrrrl (⟨x - 14, by omega⟩ : Fin 1)
    rwa [show 14 + (x - 14) = x by omega] at hh
  ·
    exact packedRootChecksllllllrrrr x (by omega) hh

theorem packedRootChecksllllllrr (x : ℕ) (hl : 12 ≤ x) (hh : x < 17) :
    fullRoot x = true := by
  by_cases cut : x < 14
  ·
    exact packedRootChecksllllllrrl x hl cut
  ·
    exact packedRootChecksllllllrrr x (by omega) hh

theorem packedRootChecksllllllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    fullRoot x = true := by
  by_cases cut : x < 12
  ·
    exact packedRootChecksllllllrl x hl cut
  ·
    exact packedRootChecksllllllrr x (by omega) hh

theorem packedRootChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    fullRoot x = true := by
  by_cases cut : x < 8
  ·
    exact packedRootCheckslllllll x hl cut
  ·
    exact packedRootChecksllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrllll : ∀ x : Fin 1, fullRoot (17 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot17

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlllr : ∀ x : Fin 1, fullRoot (18 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot18

theorem packedRootCheckslllllrlll (x : ℕ) (hl : 17 ≤ x) (hh : x < 19) :
    fullRoot x = true := by
  by_cases cut : x < 18
  ·
    have hh := packedRootCheckslllllrllll (⟨x - 17, by omega⟩ : Fin 1)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrlllr (⟨x - 18, by omega⟩ : Fin 1)
    rwa [show 18 + (x - 18) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrllrl : ∀ x : Fin 1, fullRoot (19 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot19

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrllrr : ∀ x : Fin 1, fullRoot (20 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot20

theorem packedRootCheckslllllrllr (x : ℕ) (hl : 19 ≤ x) (hh : x < 21) :
    fullRoot x = true := by
  by_cases cut : x < 20
  ·
    have hh := packedRootCheckslllllrllrl (⟨x - 19, by omega⟩ : Fin 1)
    rwa [show 19 + (x - 19) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrllrr (⟨x - 20, by omega⟩ : Fin 1)
    rwa [show 20 + (x - 20) = x by omega] at hh

theorem packedRootCheckslllllrll (x : ℕ) (hl : 17 ≤ x) (hh : x < 21) :
    fullRoot x = true := by
  by_cases cut : x < 19
  ·
    exact packedRootCheckslllllrlll x hl cut
  ·
    exact packedRootCheckslllllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlrll : ∀ x : Fin 1, fullRoot (21 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot21

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlrlr : ∀ x : Fin 1, fullRoot (22 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot22

theorem packedRootCheckslllllrlrl (x : ℕ) (hl : 21 ≤ x) (hh : x < 23) :
    fullRoot x = true := by
  by_cases cut : x < 22
  ·
    have hh := packedRootCheckslllllrlrll (⟨x - 21, by omega⟩ : Fin 1)
    rwa [show 21 + (x - 21) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrlrlr (⟨x - 22, by omega⟩ : Fin 1)
    rwa [show 22 + (x - 22) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlrrl : ∀ x : Fin 1, fullRoot (23 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot23

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlrrrl : ∀ x : Fin 1, fullRoot (24 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot24

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrlrrrr : ∀ x : Fin 1, fullRoot (25 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot25

theorem packedRootCheckslllllrlrrr (x : ℕ) (hl : 24 ≤ x) (hh : x < 26) :
    fullRoot x = true := by
  by_cases cut : x < 25
  ·
    have hh := packedRootCheckslllllrlrrrl (⟨x - 24, by omega⟩ : Fin 1)
    rwa [show 24 + (x - 24) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrlrrrr (⟨x - 25, by omega⟩ : Fin 1)
    rwa [show 25 + (x - 25) = x by omega] at hh

theorem packedRootCheckslllllrlrr (x : ℕ) (hl : 23 ≤ x) (hh : x < 26) :
    fullRoot x = true := by
  by_cases cut : x < 24
  ·
    have hh := packedRootCheckslllllrlrrl (⟨x - 23, by omega⟩ : Fin 1)
    rwa [show 23 + (x - 23) = x by omega] at hh
  ·
    exact packedRootCheckslllllrlrrr x (by omega) hh

theorem packedRootCheckslllllrlr (x : ℕ) (hl : 21 ≤ x) (hh : x < 26) :
    fullRoot x = true := by
  by_cases cut : x < 23
  ·
    exact packedRootCheckslllllrlrl x hl cut
  ·
    exact packedRootCheckslllllrlrr x (by omega) hh

theorem packedRootCheckslllllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    fullRoot x = true := by
  by_cases cut : x < 21
  ·
    exact packedRootCheckslllllrll x hl cut
  ·
    exact packedRootCheckslllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrlll : ∀ x : Fin 1, fullRoot (26 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot26

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrllr : ∀ x : Fin 1, fullRoot (27 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot27

theorem packedRootCheckslllllrrll (x : ℕ) (hl : 26 ≤ x) (hh : x < 28) :
    fullRoot x = true := by
  by_cases cut : x < 27
  ·
    have hh := packedRootCheckslllllrrlll (⟨x - 26, by omega⟩ : Fin 1)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrrllr (⟨x - 27, by omega⟩ : Fin 1)
    rwa [show 27 + (x - 27) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrlrl : ∀ x : Fin 1, fullRoot (28 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot28

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrlrr : ∀ x : Fin 1, fullRoot (29 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot29

theorem packedRootCheckslllllrrlr (x : ℕ) (hl : 28 ≤ x) (hh : x < 30) :
    fullRoot x = true := by
  by_cases cut : x < 29
  ·
    have hh := packedRootCheckslllllrrlrl (⟨x - 28, by omega⟩ : Fin 1)
    rwa [show 28 + (x - 28) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrrlrr (⟨x - 29, by omega⟩ : Fin 1)
    rwa [show 29 + (x - 29) = x by omega] at hh

theorem packedRootCheckslllllrrl (x : ℕ) (hl : 26 ≤ x) (hh : x < 30) :
    fullRoot x = true := by
  by_cases cut : x < 28
  ·
    exact packedRootCheckslllllrrll x hl cut
  ·
    exact packedRootCheckslllllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrrll : ∀ x : Fin 1, fullRoot (30 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot30

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrrlr : ∀ x : Fin 1, fullRoot (31 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot31

theorem packedRootCheckslllllrrrl (x : ℕ) (hl : 30 ≤ x) (hh : x < 32) :
    fullRoot x = true := by
  by_cases cut : x < 31
  ·
    have hh := packedRootCheckslllllrrrll (⟨x - 30, by omega⟩ : Fin 1)
    rwa [show 30 + (x - 30) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrrrlr (⟨x - 31, by omega⟩ : Fin 1)
    rwa [show 31 + (x - 31) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrrrl : ∀ x : Fin 1, fullRoot (32 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot32

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrrrrl : ∀ x : Fin 1, fullRoot (33 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot33

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllllrrrrrr : ∀ x : Fin 1, fullRoot (34 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot34

theorem packedRootCheckslllllrrrrr (x : ℕ) (hl : 33 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 34
  ·
    have hh := packedRootCheckslllllrrrrrl (⟨x - 33, by omega⟩ : Fin 1)
    rwa [show 33 + (x - 33) = x by omega] at hh
  ·
    have hh := packedRootCheckslllllrrrrrr (⟨x - 34, by omega⟩ : Fin 1)
    rwa [show 34 + (x - 34) = x by omega] at hh

theorem packedRootCheckslllllrrrr (x : ℕ) (hl : 32 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 33
  ·
    have hh := packedRootCheckslllllrrrrl (⟨x - 32, by omega⟩ : Fin 1)
    rwa [show 32 + (x - 32) = x by omega] at hh
  ·
    exact packedRootCheckslllllrrrrr x (by omega) hh

theorem packedRootCheckslllllrrr (x : ℕ) (hl : 30 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 32
  ·
    exact packedRootCheckslllllrrrl x hl cut
  ·
    exact packedRootCheckslllllrrrr x (by omega) hh

theorem packedRootCheckslllllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 30
  ·
    exact packedRootCheckslllllrrl x hl cut
  ·
    exact packedRootCheckslllllrrr x (by omega) hh

theorem packedRootCheckslllllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 26
  ·
    exact packedRootCheckslllllrl x hl cut
  ·
    exact packedRootCheckslllllrr x (by omega) hh

theorem packedRootCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    fullRoot x = true := by
  by_cases cut : x < 17
  ·
    exact packedRootChecksllllll x hl cut
  ·
    exact packedRootCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlllll : ∀ x : Fin 1, fullRoot (35 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot35

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrllllr : ∀ x : Fin 1, fullRoot (36 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot36

theorem packedRootChecksllllrllll (x : ℕ) (hl : 35 ≤ x) (hh : x < 37) :
    fullRoot x = true := by
  by_cases cut : x < 36
  ·
    have hh := packedRootChecksllllrlllll (⟨x - 35, by omega⟩ : Fin 1)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrllllr (⟨x - 36, by omega⟩ : Fin 1)
    rwa [show 36 + (x - 36) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlllrl : ∀ x : Fin 1, fullRoot (37 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot37

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlllrr : ∀ x : Fin 1, fullRoot (38 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot38

theorem packedRootChecksllllrlllr (x : ℕ) (hl : 37 ≤ x) (hh : x < 39) :
    fullRoot x = true := by
  by_cases cut : x < 38
  ·
    have hh := packedRootChecksllllrlllrl (⟨x - 37, by omega⟩ : Fin 1)
    rwa [show 37 + (x - 37) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrlllrr (⟨x - 38, by omega⟩ : Fin 1)
    rwa [show 38 + (x - 38) = x by omega] at hh

theorem packedRootChecksllllrlll (x : ℕ) (hl : 35 ≤ x) (hh : x < 39) :
    fullRoot x = true := by
  by_cases cut : x < 37
  ·
    exact packedRootChecksllllrllll x hl cut
  ·
    exact packedRootChecksllllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrllrll : ∀ x : Fin 1, fullRoot (39 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot39

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrllrlr : ∀ x : Fin 1, fullRoot (40 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot40

theorem packedRootChecksllllrllrl (x : ℕ) (hl : 39 ≤ x) (hh : x < 41) :
    fullRoot x = true := by
  by_cases cut : x < 40
  ·
    have hh := packedRootChecksllllrllrll (⟨x - 39, by omega⟩ : Fin 1)
    rwa [show 39 + (x - 39) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrllrlr (⟨x - 40, by omega⟩ : Fin 1)
    rwa [show 40 + (x - 40) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrllrrl : ∀ x : Fin 1, fullRoot (41 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot41

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrllrrr : ∀ x : Fin 1, fullRoot (42 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot42

theorem packedRootChecksllllrllrr (x : ℕ) (hl : 41 ≤ x) (hh : x < 43) :
    fullRoot x = true := by
  by_cases cut : x < 42
  ·
    have hh := packedRootChecksllllrllrrl (⟨x - 41, by omega⟩ : Fin 1)
    rwa [show 41 + (x - 41) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrllrrr (⟨x - 42, by omega⟩ : Fin 1)
    rwa [show 42 + (x - 42) = x by omega] at hh

theorem packedRootChecksllllrllr (x : ℕ) (hl : 39 ≤ x) (hh : x < 43) :
    fullRoot x = true := by
  by_cases cut : x < 41
  ·
    exact packedRootChecksllllrllrl x hl cut
  ·
    exact packedRootChecksllllrllrr x (by omega) hh

theorem packedRootChecksllllrll (x : ℕ) (hl : 35 ≤ x) (hh : x < 43) :
    fullRoot x = true := by
  by_cases cut : x < 39
  ·
    exact packedRootChecksllllrlll x hl cut
  ·
    exact packedRootChecksllllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrlll : ∀ x : Fin 1, fullRoot (43 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot43

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrllr : ∀ x : Fin 1, fullRoot (44 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot44

theorem packedRootChecksllllrlrll (x : ℕ) (hl : 43 ≤ x) (hh : x < 45) :
    fullRoot x = true := by
  by_cases cut : x < 44
  ·
    have hh := packedRootChecksllllrlrlll (⟨x - 43, by omega⟩ : Fin 1)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrlrllr (⟨x - 44, by omega⟩ : Fin 1)
    rwa [show 44 + (x - 44) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrlrl : ∀ x : Fin 1, fullRoot (45 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot45

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrlrr : ∀ x : Fin 1, fullRoot (46 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot46

theorem packedRootChecksllllrlrlr (x : ℕ) (hl : 45 ≤ x) (hh : x < 47) :
    fullRoot x = true := by
  by_cases cut : x < 46
  ·
    have hh := packedRootChecksllllrlrlrl (⟨x - 45, by omega⟩ : Fin 1)
    rwa [show 45 + (x - 45) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrlrlrr (⟨x - 46, by omega⟩ : Fin 1)
    rwa [show 46 + (x - 46) = x by omega] at hh

theorem packedRootChecksllllrlrl (x : ℕ) (hl : 43 ≤ x) (hh : x < 47) :
    fullRoot x = true := by
  by_cases cut : x < 45
  ·
    exact packedRootChecksllllrlrll x hl cut
  ·
    exact packedRootChecksllllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrrll : ∀ x : Fin 1, fullRoot (47 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot47

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrrlr : ∀ x : Fin 1, fullRoot (48 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot48

theorem packedRootChecksllllrlrrl (x : ℕ) (hl : 47 ≤ x) (hh : x < 49) :
    fullRoot x = true := by
  by_cases cut : x < 48
  ·
    have hh := packedRootChecksllllrlrrll (⟨x - 47, by omega⟩ : Fin 1)
    rwa [show 47 + (x - 47) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrlrrlr (⟨x - 48, by omega⟩ : Fin 1)
    rwa [show 48 + (x - 48) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrrrl : ∀ x : Fin 1, fullRoot (49 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot49

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrrrrl : ∀ x : Fin 1, fullRoot (50 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot50

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrlrrrrr : ∀ x : Fin 1, fullRoot (51 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot51

theorem packedRootChecksllllrlrrrr (x : ℕ) (hl : 50 ≤ x) (hh : x < 52) :
    fullRoot x = true := by
  by_cases cut : x < 51
  ·
    have hh := packedRootChecksllllrlrrrrl (⟨x - 50, by omega⟩ : Fin 1)
    rwa [show 50 + (x - 50) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrlrrrrr (⟨x - 51, by omega⟩ : Fin 1)
    rwa [show 51 + (x - 51) = x by omega] at hh

theorem packedRootChecksllllrlrrr (x : ℕ) (hl : 49 ≤ x) (hh : x < 52) :
    fullRoot x = true := by
  by_cases cut : x < 50
  ·
    have hh := packedRootChecksllllrlrrrl (⟨x - 49, by omega⟩ : Fin 1)
    rwa [show 49 + (x - 49) = x by omega] at hh
  ·
    exact packedRootChecksllllrlrrrr x (by omega) hh

theorem packedRootChecksllllrlrr (x : ℕ) (hl : 47 ≤ x) (hh : x < 52) :
    fullRoot x = true := by
  by_cases cut : x < 49
  ·
    exact packedRootChecksllllrlrrl x hl cut
  ·
    exact packedRootChecksllllrlrrr x (by omega) hh

theorem packedRootChecksllllrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    fullRoot x = true := by
  by_cases cut : x < 47
  ·
    exact packedRootChecksllllrlrl x hl cut
  ·
    exact packedRootChecksllllrlrr x (by omega) hh

theorem packedRootChecksllllrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    fullRoot x = true := by
  by_cases cut : x < 43
  ·
    exact packedRootChecksllllrll x hl cut
  ·
    exact packedRootChecksllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrllll : ∀ x : Fin 1, fullRoot (52 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot52

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlllr : ∀ x : Fin 1, fullRoot (53 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot53

theorem packedRootChecksllllrrlll (x : ℕ) (hl : 52 ≤ x) (hh : x < 54) :
    fullRoot x = true := by
  by_cases cut : x < 53
  ·
    have hh := packedRootChecksllllrrllll (⟨x - 52, by omega⟩ : Fin 1)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrlllr (⟨x - 53, by omega⟩ : Fin 1)
    rwa [show 53 + (x - 53) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrllrl : ∀ x : Fin 1, fullRoot (54 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot54

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrllrr : ∀ x : Fin 1, fullRoot (55 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot55

theorem packedRootChecksllllrrllr (x : ℕ) (hl : 54 ≤ x) (hh : x < 56) :
    fullRoot x = true := by
  by_cases cut : x < 55
  ·
    have hh := packedRootChecksllllrrllrl (⟨x - 54, by omega⟩ : Fin 1)
    rwa [show 54 + (x - 54) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrllrr (⟨x - 55, by omega⟩ : Fin 1)
    rwa [show 55 + (x - 55) = x by omega] at hh

theorem packedRootChecksllllrrll (x : ℕ) (hl : 52 ≤ x) (hh : x < 56) :
    fullRoot x = true := by
  by_cases cut : x < 54
  ·
    exact packedRootChecksllllrrlll x hl cut
  ·
    exact packedRootChecksllllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlrll : ∀ x : Fin 1, fullRoot (56 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot56

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlrlr : ∀ x : Fin 1, fullRoot (57 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot57

theorem packedRootChecksllllrrlrl (x : ℕ) (hl : 56 ≤ x) (hh : x < 58) :
    fullRoot x = true := by
  by_cases cut : x < 57
  ·
    have hh := packedRootChecksllllrrlrll (⟨x - 56, by omega⟩ : Fin 1)
    rwa [show 56 + (x - 56) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrlrlr (⟨x - 57, by omega⟩ : Fin 1)
    rwa [show 57 + (x - 57) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlrrl : ∀ x : Fin 1, fullRoot (58 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot58

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlrrrl : ∀ x : Fin 1, fullRoot (59 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot59

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrlrrrr : ∀ x : Fin 1, fullRoot (60 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot60

theorem packedRootChecksllllrrlrrr (x : ℕ) (hl : 59 ≤ x) (hh : x < 61) :
    fullRoot x = true := by
  by_cases cut : x < 60
  ·
    have hh := packedRootChecksllllrrlrrrl (⟨x - 59, by omega⟩ : Fin 1)
    rwa [show 59 + (x - 59) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrlrrrr (⟨x - 60, by omega⟩ : Fin 1)
    rwa [show 60 + (x - 60) = x by omega] at hh

theorem packedRootChecksllllrrlrr (x : ℕ) (hl : 58 ≤ x) (hh : x < 61) :
    fullRoot x = true := by
  by_cases cut : x < 59
  ·
    have hh := packedRootChecksllllrrlrrl (⟨x - 58, by omega⟩ : Fin 1)
    rwa [show 58 + (x - 58) = x by omega] at hh
  ·
    exact packedRootChecksllllrrlrrr x (by omega) hh

theorem packedRootChecksllllrrlr (x : ℕ) (hl : 56 ≤ x) (hh : x < 61) :
    fullRoot x = true := by
  by_cases cut : x < 58
  ·
    exact packedRootChecksllllrrlrl x hl cut
  ·
    exact packedRootChecksllllrrlrr x (by omega) hh

theorem packedRootChecksllllrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    fullRoot x = true := by
  by_cases cut : x < 56
  ·
    exact packedRootChecksllllrrll x hl cut
  ·
    exact packedRootChecksllllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrlll : ∀ x : Fin 1, fullRoot (61 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot61

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrllr : ∀ x : Fin 1, fullRoot (62 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot62

theorem packedRootChecksllllrrrll (x : ℕ) (hl : 61 ≤ x) (hh : x < 63) :
    fullRoot x = true := by
  by_cases cut : x < 62
  ·
    have hh := packedRootChecksllllrrrlll (⟨x - 61, by omega⟩ : Fin 1)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrrllr (⟨x - 62, by omega⟩ : Fin 1)
    rwa [show 62 + (x - 62) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrlrl : ∀ x : Fin 1, fullRoot (63 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot63

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrlrr : ∀ x : Fin 1, fullRoot (64 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot64

theorem packedRootChecksllllrrrlr (x : ℕ) (hl : 63 ≤ x) (hh : x < 65) :
    fullRoot x = true := by
  by_cases cut : x < 64
  ·
    have hh := packedRootChecksllllrrrlrl (⟨x - 63, by omega⟩ : Fin 1)
    rwa [show 63 + (x - 63) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrrlrr (⟨x - 64, by omega⟩ : Fin 1)
    rwa [show 64 + (x - 64) = x by omega] at hh

theorem packedRootChecksllllrrrl (x : ℕ) (hl : 61 ≤ x) (hh : x < 65) :
    fullRoot x = true := by
  by_cases cut : x < 63
  ·
    exact packedRootChecksllllrrrll x hl cut
  ·
    exact packedRootChecksllllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrrll : ∀ x : Fin 1, fullRoot (65 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot65

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrrlr : ∀ x : Fin 1, fullRoot (66 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot66

theorem packedRootChecksllllrrrrl (x : ℕ) (hl : 65 ≤ x) (hh : x < 67) :
    fullRoot x = true := by
  by_cases cut : x < 66
  ·
    have hh := packedRootChecksllllrrrrll (⟨x - 65, by omega⟩ : Fin 1)
    rwa [show 65 + (x - 65) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrrrlr (⟨x - 66, by omega⟩ : Fin 1)
    rwa [show 66 + (x - 66) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrrrl : ∀ x : Fin 1, fullRoot (67 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot67

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrrrrl : ∀ x : Fin 1, fullRoot (68 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot68

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllllrrrrrrr : ∀ x : Fin 1, fullRoot (69 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot69

theorem packedRootChecksllllrrrrrr (x : ℕ) (hl : 68 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 69
  ·
    have hh := packedRootChecksllllrrrrrrl (⟨x - 68, by omega⟩ : Fin 1)
    rwa [show 68 + (x - 68) = x by omega] at hh
  ·
    have hh := packedRootChecksllllrrrrrrr (⟨x - 69, by omega⟩ : Fin 1)
    rwa [show 69 + (x - 69) = x by omega] at hh

theorem packedRootChecksllllrrrrr (x : ℕ) (hl : 67 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 68
  ·
    have hh := packedRootChecksllllrrrrrl (⟨x - 67, by omega⟩ : Fin 1)
    rwa [show 67 + (x - 67) = x by omega] at hh
  ·
    exact packedRootChecksllllrrrrrr x (by omega) hh

theorem packedRootChecksllllrrrr (x : ℕ) (hl : 65 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 67
  ·
    exact packedRootChecksllllrrrrl x hl cut
  ·
    exact packedRootChecksllllrrrrr x (by omega) hh

theorem packedRootChecksllllrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 65
  ·
    exact packedRootChecksllllrrrl x hl cut
  ·
    exact packedRootChecksllllrrrr x (by omega) hh

theorem packedRootChecksllllrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 61
  ·
    exact packedRootChecksllllrrl x hl cut
  ·
    exact packedRootChecksllllrrr x (by omega) hh

theorem packedRootChecksllllr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 52
  ·
    exact packedRootChecksllllrl x hl cut
  ·
    exact packedRootChecksllllrr x (by omega) hh

theorem packedRootChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    fullRoot x = true := by
  by_cases cut : x < 35
  ·
    exact packedRootCheckslllll x hl cut
  ·
    exact packedRootChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllllll : ∀ x : Fin 1, fullRoot (70 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot70

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlllllr : ∀ x : Fin 1, fullRoot (71 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot71

theorem packedRootCheckslllrlllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 72) :
    fullRoot x = true := by
  by_cases cut : x < 71
  ·
    have hh := packedRootCheckslllrllllll (⟨x - 70, by omega⟩ : Fin 1)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlllllr (⟨x - 71, by omega⟩ : Fin 1)
    rwa [show 71 + (x - 71) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllllrl : ∀ x : Fin 1, fullRoot (72 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot72

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllllrr : ∀ x : Fin 1, fullRoot (73 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot73

theorem packedRootCheckslllrllllr (x : ℕ) (hl : 72 ≤ x) (hh : x < 74) :
    fullRoot x = true := by
  by_cases cut : x < 73
  ·
    have hh := packedRootCheckslllrllllrl (⟨x - 72, by omega⟩ : Fin 1)
    rwa [show 72 + (x - 72) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrllllrr (⟨x - 73, by omega⟩ : Fin 1)
    rwa [show 73 + (x - 73) = x by omega] at hh

theorem packedRootCheckslllrllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 74) :
    fullRoot x = true := by
  by_cases cut : x < 72
  ·
    exact packedRootCheckslllrlllll x hl cut
  ·
    exact packedRootCheckslllrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlllrll : ∀ x : Fin 1, fullRoot (74 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot74

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlllrlr : ∀ x : Fin 1, fullRoot (75 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot75

theorem packedRootCheckslllrlllrl (x : ℕ) (hl : 74 ≤ x) (hh : x < 76) :
    fullRoot x = true := by
  by_cases cut : x < 75
  ·
    have hh := packedRootCheckslllrlllrll (⟨x - 74, by omega⟩ : Fin 1)
    rwa [show 74 + (x - 74) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlllrlr (⟨x - 75, by omega⟩ : Fin 1)
    rwa [show 75 + (x - 75) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlllrrl : ∀ x : Fin 1, fullRoot (76 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot76

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlllrrr : ∀ x : Fin 1, fullRoot (77 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot77

theorem packedRootCheckslllrlllrr (x : ℕ) (hl : 76 ≤ x) (hh : x < 78) :
    fullRoot x = true := by
  by_cases cut : x < 77
  ·
    have hh := packedRootCheckslllrlllrrl (⟨x - 76, by omega⟩ : Fin 1)
    rwa [show 76 + (x - 76) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlllrrr (⟨x - 77, by omega⟩ : Fin 1)
    rwa [show 77 + (x - 77) = x by omega] at hh

theorem packedRootCheckslllrlllr (x : ℕ) (hl : 74 ≤ x) (hh : x < 78) :
    fullRoot x = true := by
  by_cases cut : x < 76
  ·
    exact packedRootCheckslllrlllrl x hl cut
  ·
    exact packedRootCheckslllrlllrr x (by omega) hh

theorem packedRootCheckslllrlll (x : ℕ) (hl : 70 ≤ x) (hh : x < 78) :
    fullRoot x = true := by
  by_cases cut : x < 74
  ·
    exact packedRootCheckslllrllll x hl cut
  ·
    exact packedRootCheckslllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrlll : ∀ x : Fin 1, fullRoot (78 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot78

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrllr : ∀ x : Fin 1, fullRoot (79 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot79

theorem packedRootCheckslllrllrll (x : ℕ) (hl : 78 ≤ x) (hh : x < 80) :
    fullRoot x = true := by
  by_cases cut : x < 79
  ·
    have hh := packedRootCheckslllrllrlll (⟨x - 78, by omega⟩ : Fin 1)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrllrllr (⟨x - 79, by omega⟩ : Fin 1)
    rwa [show 79 + (x - 79) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrlrl : ∀ x : Fin 1, fullRoot (80 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot80

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrlrr : ∀ x : Fin 1, fullRoot (81 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot81

theorem packedRootCheckslllrllrlr (x : ℕ) (hl : 80 ≤ x) (hh : x < 82) :
    fullRoot x = true := by
  by_cases cut : x < 81
  ·
    have hh := packedRootCheckslllrllrlrl (⟨x - 80, by omega⟩ : Fin 1)
    rwa [show 80 + (x - 80) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrllrlrr (⟨x - 81, by omega⟩ : Fin 1)
    rwa [show 81 + (x - 81) = x by omega] at hh

theorem packedRootCheckslllrllrl (x : ℕ) (hl : 78 ≤ x) (hh : x < 82) :
    fullRoot x = true := by
  by_cases cut : x < 80
  ·
    exact packedRootCheckslllrllrll x hl cut
  ·
    exact packedRootCheckslllrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrrll : ∀ x : Fin 1, fullRoot (82 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot82

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrrlr : ∀ x : Fin 1, fullRoot (83 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot83

theorem packedRootCheckslllrllrrl (x : ℕ) (hl : 82 ≤ x) (hh : x < 84) :
    fullRoot x = true := by
  by_cases cut : x < 83
  ·
    have hh := packedRootCheckslllrllrrll (⟨x - 82, by omega⟩ : Fin 1)
    rwa [show 82 + (x - 82) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrllrrlr (⟨x - 83, by omega⟩ : Fin 1)
    rwa [show 83 + (x - 83) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrrrl : ∀ x : Fin 1, fullRoot (84 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot84

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrrrrl : ∀ x : Fin 1, fullRoot (85 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot85

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrllrrrrr : ∀ x : Fin 1, fullRoot (86 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot86

theorem packedRootCheckslllrllrrrr (x : ℕ) (hl : 85 ≤ x) (hh : x < 87) :
    fullRoot x = true := by
  by_cases cut : x < 86
  ·
    have hh := packedRootCheckslllrllrrrrl (⟨x - 85, by omega⟩ : Fin 1)
    rwa [show 85 + (x - 85) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrllrrrrr (⟨x - 86, by omega⟩ : Fin 1)
    rwa [show 86 + (x - 86) = x by omega] at hh

theorem packedRootCheckslllrllrrr (x : ℕ) (hl : 84 ≤ x) (hh : x < 87) :
    fullRoot x = true := by
  by_cases cut : x < 85
  ·
    have hh := packedRootCheckslllrllrrrl (⟨x - 84, by omega⟩ : Fin 1)
    rwa [show 84 + (x - 84) = x by omega] at hh
  ·
    exact packedRootCheckslllrllrrrr x (by omega) hh

theorem packedRootCheckslllrllrr (x : ℕ) (hl : 82 ≤ x) (hh : x < 87) :
    fullRoot x = true := by
  by_cases cut : x < 84
  ·
    exact packedRootCheckslllrllrrl x hl cut
  ·
    exact packedRootCheckslllrllrrr x (by omega) hh

theorem packedRootCheckslllrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    fullRoot x = true := by
  by_cases cut : x < 82
  ·
    exact packedRootCheckslllrllrl x hl cut
  ·
    exact packedRootCheckslllrllrr x (by omega) hh

theorem packedRootCheckslllrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    fullRoot x = true := by
  by_cases cut : x < 78
  ·
    exact packedRootCheckslllrlll x hl cut
  ·
    exact packedRootCheckslllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrllll : ∀ x : Fin 1, fullRoot (87 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot87

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlllr : ∀ x : Fin 1, fullRoot (88 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot88

theorem packedRootCheckslllrlrlll (x : ℕ) (hl : 87 ≤ x) (hh : x < 89) :
    fullRoot x = true := by
  by_cases cut : x < 88
  ·
    have hh := packedRootCheckslllrlrllll (⟨x - 87, by omega⟩ : Fin 1)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrlllr (⟨x - 88, by omega⟩ : Fin 1)
    rwa [show 88 + (x - 88) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrllrl : ∀ x : Fin 1, fullRoot (89 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot89

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrllrr : ∀ x : Fin 1, fullRoot (90 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot90

theorem packedRootCheckslllrlrllr (x : ℕ) (hl : 89 ≤ x) (hh : x < 91) :
    fullRoot x = true := by
  by_cases cut : x < 90
  ·
    have hh := packedRootCheckslllrlrllrl (⟨x - 89, by omega⟩ : Fin 1)
    rwa [show 89 + (x - 89) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrllrr (⟨x - 90, by omega⟩ : Fin 1)
    rwa [show 90 + (x - 90) = x by omega] at hh

theorem packedRootCheckslllrlrll (x : ℕ) (hl : 87 ≤ x) (hh : x < 91) :
    fullRoot x = true := by
  by_cases cut : x < 89
  ·
    exact packedRootCheckslllrlrlll x hl cut
  ·
    exact packedRootCheckslllrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlrll : ∀ x : Fin 1, fullRoot (91 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot91

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlrlr : ∀ x : Fin 1, fullRoot (92 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot92

theorem packedRootCheckslllrlrlrl (x : ℕ) (hl : 91 ≤ x) (hh : x < 93) :
    fullRoot x = true := by
  by_cases cut : x < 92
  ·
    have hh := packedRootCheckslllrlrlrll (⟨x - 91, by omega⟩ : Fin 1)
    rwa [show 91 + (x - 91) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrlrlr (⟨x - 92, by omega⟩ : Fin 1)
    rwa [show 92 + (x - 92) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlrrl : ∀ x : Fin 1, fullRoot (93 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot93

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlrrrl : ∀ x : Fin 1, fullRoot (94 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot94

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrlrrrr : ∀ x : Fin 1, fullRoot (95 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot95

theorem packedRootCheckslllrlrlrrr (x : ℕ) (hl : 94 ≤ x) (hh : x < 96) :
    fullRoot x = true := by
  by_cases cut : x < 95
  ·
    have hh := packedRootCheckslllrlrlrrrl (⟨x - 94, by omega⟩ : Fin 1)
    rwa [show 94 + (x - 94) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrlrrrr (⟨x - 95, by omega⟩ : Fin 1)
    rwa [show 95 + (x - 95) = x by omega] at hh

theorem packedRootCheckslllrlrlrr (x : ℕ) (hl : 93 ≤ x) (hh : x < 96) :
    fullRoot x = true := by
  by_cases cut : x < 94
  ·
    have hh := packedRootCheckslllrlrlrrl (⟨x - 93, by omega⟩ : Fin 1)
    rwa [show 93 + (x - 93) = x by omega] at hh
  ·
    exact packedRootCheckslllrlrlrrr x (by omega) hh

theorem packedRootCheckslllrlrlr (x : ℕ) (hl : 91 ≤ x) (hh : x < 96) :
    fullRoot x = true := by
  by_cases cut : x < 93
  ·
    exact packedRootCheckslllrlrlrl x hl cut
  ·
    exact packedRootCheckslllrlrlrr x (by omega) hh

theorem packedRootCheckslllrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    fullRoot x = true := by
  by_cases cut : x < 91
  ·
    exact packedRootCheckslllrlrll x hl cut
  ·
    exact packedRootCheckslllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrlll : ∀ x : Fin 1, fullRoot (96 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot96

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrllr : ∀ x : Fin 1, fullRoot (97 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot97

theorem packedRootCheckslllrlrrll (x : ℕ) (hl : 96 ≤ x) (hh : x < 98) :
    fullRoot x = true := by
  by_cases cut : x < 97
  ·
    have hh := packedRootCheckslllrlrrlll (⟨x - 96, by omega⟩ : Fin 1)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrrllr (⟨x - 97, by omega⟩ : Fin 1)
    rwa [show 97 + (x - 97) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrlrl : ∀ x : Fin 1, fullRoot (98 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot98

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrlrr : ∀ x : Fin 1, fullRoot (99 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrlrrlr (x : ℕ) (hl : 98 ≤ x) (hh : x < 100) :
    fullRoot x = true := by
  by_cases cut : x < 99
  ·
    have hh := packedRootCheckslllrlrrlrl (⟨x - 98, by omega⟩ : Fin 1)
    rwa [show 98 + (x - 98) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrrlrr (⟨x - 99, by omega⟩ : Fin 1)
    rwa [show 99 + (x - 99) = x by omega] at hh

theorem packedRootCheckslllrlrrl (x : ℕ) (hl : 96 ≤ x) (hh : x < 100) :
    fullRoot x = true := by
  by_cases cut : x < 98
  ·
    exact packedRootCheckslllrlrrll x hl cut
  ·
    exact packedRootCheckslllrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrrll : ∀ x : Fin 1, fullRoot (100 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot100

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrrlr : ∀ x : Fin 1, fullRoot (101 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot101

theorem packedRootCheckslllrlrrrl (x : ℕ) (hl : 100 ≤ x) (hh : x < 102) :
    fullRoot x = true := by
  by_cases cut : x < 101
  ·
    have hh := packedRootCheckslllrlrrrll (⟨x - 100, by omega⟩ : Fin 1)
    rwa [show 100 + (x - 100) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrrrlr (⟨x - 101, by omega⟩ : Fin 1)
    rwa [show 101 + (x - 101) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrrrl : ∀ x : Fin 1, fullRoot (102 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot102

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrrrrl : ∀ x : Fin 1, fullRoot (103 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot103

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrlrrrrrr : ∀ x : Fin 1, fullRoot (104 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrlrrrrr (x : ℕ) (hl : 103 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 104
  ·
    have hh := packedRootCheckslllrlrrrrrl (⟨x - 103, by omega⟩ : Fin 1)
    rwa [show 103 + (x - 103) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrlrrrrrr (⟨x - 104, by omega⟩ : Fin 1)
    rwa [show 104 + (x - 104) = x by omega] at hh

theorem packedRootCheckslllrlrrrr (x : ℕ) (hl : 102 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 103
  ·
    have hh := packedRootCheckslllrlrrrrl (⟨x - 102, by omega⟩ : Fin 1)
    rwa [show 102 + (x - 102) = x by omega] at hh
  ·
    exact packedRootCheckslllrlrrrrr x (by omega) hh

theorem packedRootCheckslllrlrrr (x : ℕ) (hl : 100 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 102
  ·
    exact packedRootCheckslllrlrrrl x hl cut
  ·
    exact packedRootCheckslllrlrrrr x (by omega) hh

theorem packedRootCheckslllrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 100
  ·
    exact packedRootCheckslllrlrrl x hl cut
  ·
    exact packedRootCheckslllrlrrr x (by omega) hh

theorem packedRootCheckslllrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 96
  ·
    exact packedRootCheckslllrlrl x hl cut
  ·
    exact packedRootCheckslllrlrr x (by omega) hh

theorem packedRootCheckslllrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    fullRoot x = true := by
  by_cases cut : x < 87
  ·
    exact packedRootCheckslllrll x hl cut
  ·
    exact packedRootCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlllll : ∀ x : Fin 1, fullRoot (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllllr : ∀ x : Fin 1, fullRoot (106 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrllll (x : ℕ) (hl : 105 ≤ x) (hh : x < 107) :
    fullRoot x = true := by
  by_cases cut : x < 106
  ·
    have hh := packedRootCheckslllrrlllll (⟨x - 105, by omega⟩ : Fin 1)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrllllr (⟨x - 106, by omega⟩ : Fin 1)
    rwa [show 106 + (x - 106) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlllrl : ∀ x : Fin 1, fullRoot (107 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlllrr : ∀ x : Fin 1, fullRoot (108 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrlllr (x : ℕ) (hl : 107 ≤ x) (hh : x < 109) :
    fullRoot x = true := by
  by_cases cut : x < 108
  ·
    have hh := packedRootCheckslllrrlllrl (⟨x - 107, by omega⟩ : Fin 1)
    rwa [show 107 + (x - 107) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrlllrr (⟨x - 108, by omega⟩ : Fin 1)
    rwa [show 108 + (x - 108) = x by omega] at hh

theorem packedRootCheckslllrrlll (x : ℕ) (hl : 105 ≤ x) (hh : x < 109) :
    fullRoot x = true := by
  by_cases cut : x < 107
  ·
    exact packedRootCheckslllrrllll x hl cut
  ·
    exact packedRootCheckslllrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllrll : ∀ x : Fin 1, fullRoot (109 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllrlr : ∀ x : Fin 1, fullRoot (110 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrllrl (x : ℕ) (hl : 109 ≤ x) (hh : x < 111) :
    fullRoot x = true := by
  by_cases cut : x < 110
  ·
    have hh := packedRootCheckslllrrllrll (⟨x - 109, by omega⟩ : Fin 1)
    rwa [show 109 + (x - 109) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrllrlr (⟨x - 110, by omega⟩ : Fin 1)
    rwa [show 110 + (x - 110) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllrrl : ∀ x : Fin 1, fullRoot (111 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllrrrl : ∀ x : Fin 1, fullRoot (112 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrllrrrr : ∀ x : Fin 1, fullRoot (113 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrllrrr (x : ℕ) (hl : 112 ≤ x) (hh : x < 114) :
    fullRoot x = true := by
  by_cases cut : x < 113
  ·
    have hh := packedRootCheckslllrrllrrrl (⟨x - 112, by omega⟩ : Fin 1)
    rwa [show 112 + (x - 112) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrllrrrr (⟨x - 113, by omega⟩ : Fin 1)
    rwa [show 113 + (x - 113) = x by omega] at hh

theorem packedRootCheckslllrrllrr (x : ℕ) (hl : 111 ≤ x) (hh : x < 114) :
    fullRoot x = true := by
  by_cases cut : x < 112
  ·
    have hh := packedRootCheckslllrrllrrl (⟨x - 111, by omega⟩ : Fin 1)
    rwa [show 111 + (x - 111) = x by omega] at hh
  ·
    exact packedRootCheckslllrrllrrr x (by omega) hh

theorem packedRootCheckslllrrllr (x : ℕ) (hl : 109 ≤ x) (hh : x < 114) :
    fullRoot x = true := by
  by_cases cut : x < 111
  ·
    exact packedRootCheckslllrrllrl x hl cut
  ·
    exact packedRootCheckslllrrllrr x (by omega) hh

theorem packedRootCheckslllrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 114) :
    fullRoot x = true := by
  by_cases cut : x < 109
  ·
    exact packedRootCheckslllrrlll x hl cut
  ·
    exact packedRootCheckslllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrlll : ∀ x : Fin 1, fullRoot (114 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrllr : ∀ x : Fin 1, fullRoot (115 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrlrll (x : ℕ) (hl : 114 ≤ x) (hh : x < 116) :
    fullRoot x = true := by
  by_cases cut : x < 115
  ·
    have hh := packedRootCheckslllrrlrlll (⟨x - 114, by omega⟩ : Fin 1)
    rwa [show 114 + (x - 114) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrlrllr (⟨x - 115, by omega⟩ : Fin 1)
    rwa [show 115 + (x - 115) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrlrl : ∀ x : Fin 1, fullRoot (116 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot116

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrlrr : ∀ x : Fin 1, fullRoot (117 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot117

theorem packedRootCheckslllrrlrlr (x : ℕ) (hl : 116 ≤ x) (hh : x < 118) :
    fullRoot x = true := by
  by_cases cut : x < 117
  ·
    have hh := packedRootCheckslllrrlrlrl (⟨x - 116, by omega⟩ : Fin 1)
    rwa [show 116 + (x - 116) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrlrlrr (⟨x - 117, by omega⟩ : Fin 1)
    rwa [show 117 + (x - 117) = x by omega] at hh

theorem packedRootCheckslllrrlrl (x : ℕ) (hl : 114 ≤ x) (hh : x < 118) :
    fullRoot x = true := by
  by_cases cut : x < 116
  ·
    exact packedRootCheckslllrrlrll x hl cut
  ·
    exact packedRootCheckslllrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrrll : ∀ x : Fin 1, fullRoot (118 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrrlr : ∀ x : Fin 1, fullRoot (119 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrlrrl (x : ℕ) (hl : 118 ≤ x) (hh : x < 120) :
    fullRoot x = true := by
  by_cases cut : x < 119
  ·
    have hh := packedRootCheckslllrrlrrll (⟨x - 118, by omega⟩ : Fin 1)
    rwa [show 118 + (x - 118) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrlrrlr (⟨x - 119, by omega⟩ : Fin 1)
    rwa [show 119 + (x - 119) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrrrl : ∀ x : Fin 1, fullRoot (120 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrrrrl : ∀ x : Fin 1, fullRoot (121 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrlrrrrr : ∀ x : Fin 1, fullRoot (122 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrlrrrr (x : ℕ) (hl : 121 ≤ x) (hh : x < 123) :
    fullRoot x = true := by
  by_cases cut : x < 122
  ·
    have hh := packedRootCheckslllrrlrrrrl (⟨x - 121, by omega⟩ : Fin 1)
    rwa [show 121 + (x - 121) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrlrrrrr (⟨x - 122, by omega⟩ : Fin 1)
    rwa [show 122 + (x - 122) = x by omega] at hh

theorem packedRootCheckslllrrlrrr (x : ℕ) (hl : 120 ≤ x) (hh : x < 123) :
    fullRoot x = true := by
  by_cases cut : x < 121
  ·
    have hh := packedRootCheckslllrrlrrrl (⟨x - 120, by omega⟩ : Fin 1)
    rwa [show 120 + (x - 120) = x by omega] at hh
  ·
    exact packedRootCheckslllrrlrrrr x (by omega) hh

theorem packedRootCheckslllrrlrr (x : ℕ) (hl : 118 ≤ x) (hh : x < 123) :
    fullRoot x = true := by
  by_cases cut : x < 120
  ·
    exact packedRootCheckslllrrlrrl x hl cut
  ·
    exact packedRootCheckslllrrlrrr x (by omega) hh

theorem packedRootCheckslllrrlr (x : ℕ) (hl : 114 ≤ x) (hh : x < 123) :
    fullRoot x = true := by
  by_cases cut : x < 118
  ·
    exact packedRootCheckslllrrlrl x hl cut
  ·
    exact packedRootCheckslllrrlrr x (by omega) hh

theorem packedRootCheckslllrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 123) :
    fullRoot x = true := by
  by_cases cut : x < 114
  ·
    exact packedRootCheckslllrrll x hl cut
  ·
    exact packedRootCheckslllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrllll : ∀ x : Fin 1, fullRoot (123 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlllr : ∀ x : Fin 1, fullRoot (124 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrlll (x : ℕ) (hl : 123 ≤ x) (hh : x < 125) :
    fullRoot x = true := by
  by_cases cut : x < 124
  ·
    have hh := packedRootCheckslllrrrllll (⟨x - 123, by omega⟩ : Fin 1)
    rwa [show 123 + (x - 123) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrlllr (⟨x - 124, by omega⟩ : Fin 1)
    rwa [show 124 + (x - 124) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrllrl : ∀ x : Fin 1, fullRoot (125 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrllrr : ∀ x : Fin 1, fullRoot (126 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrllr (x : ℕ) (hl : 125 ≤ x) (hh : x < 127) :
    fullRoot x = true := by
  by_cases cut : x < 126
  ·
    have hh := packedRootCheckslllrrrllrl (⟨x - 125, by omega⟩ : Fin 1)
    rwa [show 125 + (x - 125) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrllrr (⟨x - 126, by omega⟩ : Fin 1)
    rwa [show 126 + (x - 126) = x by omega] at hh

end JR13
