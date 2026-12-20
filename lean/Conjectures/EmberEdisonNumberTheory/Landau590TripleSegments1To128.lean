import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr24
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr36
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr48
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr84
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr108
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr120

-- Published chunks of jesse314's Landau cells 576 through 591 proof
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/255347cc46b2eadf3cc94a662bb03d9492feebbb

namespace Landau590Assembly


def box (i row col : Nat) : Nat :=
  let den := 25920000
  let b1 : Landau.ExponentCell :=
    ⟨Landau.commonBetaNum 1200 300 i row, Landau.commonBetaNum 1200 300 i (row+1)⟩
  let b2 : Landau.ExponentCell :=
    ⟨Landau.commonBetaNum 1200 300 i col, Landau.commonBetaNum 1200 300 i (col+1)⟩
  let intervals := Landau.thirdPrimeLowerIntervalsFast b1 b2
    (Landau.commonBetaNum 1200 300 i 0) b2.lo
    ((2 * 1200 + i + 1) * 6 * 300) ((10 * 1200 - i - 1) * 2 * 300) (den / 2)
  Landau.mulDown (Landau.weightedReciprocalLowerCompact intervals den)
    (Landau.floorScaled (den * den) (b1.hi * b2.hi))

def boxes (i row start len : Nat) : Nat :=
  ((List.range len).map (fun j => box i row (start+j+1))).sum

theorem boxes_add (i row s a b : Nat) :
    boxes i row s (a+b) = boxes i row s a + boxes i row (s+a) b := by
  unfold boxes
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => box i row (s+j+1)) a b

theorem boxes_join {i row s a b e f : Nat}
    (left : boxes i row s a = e) (right : boxes i row (s+a) b = f) :
    boxes i row s (a+b) = e+f :=
  (boxes_add i row s a b).trans (congrArg₂ (· + ·) left right)

theorem weightedBox_eq (i row : Nat) :
    Landau.weightedRowBoxSumCompact 1200 300 i 25920000 row = boxes i row 0 (row-1) := by
  unfold Landau.weightedRowBoxSumCompact boxes box
  rw [Landau.foldl_add_eq_sum_map]
  simp only [Nat.zero_add]



def boxChecks (i row : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | start, (len, sum) :: rest =>
      boxes i row start len = sum ∧ boxChecks i row (start+len) rest

theorem boxChecks_sound (i row start : Nat) (xs : List (Nat × Nat))
    (h : boxChecks i row start xs) :
    boxes i row start (xs.map Prod.fst).sum = (xs.map Prod.snd).sum := by
  induction xs generalizing start with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨len, total⟩
      rcases h with ⟨head, tail⟩
      exact boxes_join head (ih (start+len) tail)

def tripleChecks (i : Nat) : Nat → List (List (Nat × Nat)) → Prop
  | _, [] => True
  | start, xs :: rest =>
      (xs.map Prod.fst).sum = start ∧
      boxChecks i (start+1) 0 xs ∧ tripleChecks i (start+1) rest

def tripleBlock (i start len : Nat) : Nat :=
  Landau.weightedTripleChunkCompact 1200 300 i 25920000
    (Landau.floorScaled (4 * 1200 + 5 * i - 3) 25920000) start len

def tripleValue (i : Nat) (xs : List (Nat × Nat)) : Nat :=
  let w := Landau.floorScaled (4 * 1200 + 5 * i - 3) 25920000
  Landau.mulDown (Landau.mulDown w w) (xs.map Prod.snd).sum

theorem tripleBlock_add (i s a b : Nat) :
    tripleBlock i s (a+b) = tripleBlock i s a + tripleBlock i (s+a) b := by
  unfold tripleBlock Landau.weightedTripleChunkCompact
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j =>
      Landau.weightedTripleRowTermCompact 1200 300 i 25920000
        (Landau.floorScaled (4 * 1200 + 5 * i - 3) 25920000) (s+j+1)) a b

theorem tripleChecks_sound (i start : Nat) (xss : List (List (Nat × Nat)))
    (h : tripleChecks i start xss) :
    tripleBlock i start xss.length = (xss.map (tripleValue i)).sum := by
  induction xss generalizing start with
  | nil => rfl
  | cons xs rest ih =>
      rcases h with ⟨lengths, checked, more⟩
      have first : tripleBlock i start 1 = tripleValue i xs := by
        change Landau.weightedTripleRowTermCompact 1200 300 i 25920000
          (Landau.floorScaled (4 * 1200 + 5 * i - 3) 25920000) (start+1) = tripleValue i xs
        unfold Landau.weightedTripleRowTermCompact tripleValue
        have total := boxChecks_sound i (start+1) 0 xs checked
        rw [lengths] at total
        rw [weightedBox_eq, Nat.add_sub_cancel, total]
      simp only [List.length_cons, Nat.add_comm rest.length 1, List.map_cons, List.sum_cons]
      exact (tripleBlock_add i start 1 rest.length).trans (congrArg₂ (· + ·) first (ih _ more))



private def chunk (start len : Nat) : Nat :=
  Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300)
    (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) start len

private theorem chunk_add (start a b : Nat) :
    chunk start (a+b) = chunk start a + chunk (start+a) b := by
  unfold chunk Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using Landau.range_map_sum_add (fun j =>
    Landau.weightedTripleRowTerm 1200 300 590 (72 * 1200 * 300)
      (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) (start+j+1)) a b


private def data32 : List (List (Nat × Nat)) := [[(32,5285120086211375)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row32 : chunk 32 1 = 472114492 := by
  have h : tripleChecks 590 32 data32 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 32 data32 h).trans (by decide +kernel)


private def data33 : List (List (Nat × Nat)) := [[(33,5556517128400227)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row33 : chunk 33 1 = 496358118 := by
  have h : tripleChecks 590 33 data33 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 33 data33 h).trans (by decide +kernel)


private def data34 : List (List (Nat × Nat)) := [[(34,5831699061186874)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row34 : chunk 34 1 = 520939845 := by
  have h : tripleChecks 590 34 data34 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 34 data34 h).trans (by decide +kernel)


private def data35 : List (List (Nat × Nat)) := [[(35,6110494329637502)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row35 : chunk 35 1 = 545844347 := by
  have h : tripleChecks 590 35 data35 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 35 data35 h).trans (by decide +kernel)


private def data60 : List (List (Nat × Nat)) := [[(48,9693501135316055),(12,4712997097164356)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row60 : chunk 60 1 = 1286918080 := by
  have h : tripleChecks 590 60 data60 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 60 data60 h).trans (by decide +kernel)


private def data61 : List (List (Nat × Nat)) := [[(48,9667776777775071),(13,5129145847827584)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row61 : chunk 61 1 = 1321794301 := by
  have h : tripleChecks 590 61 data61 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 61 data61 h).trans (by decide +kernel)


private def data62 : List (List (Nat × Nat)) := [[(48,9643177174173285),(14,5548561248806130)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row62 : chunk 62 1 = 1357062801 := by
  have h : tripleChecks 590 62 data62 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 62 data62 h).trans (by decide +kernel)


private def data63 : List (List (Nat × Nat)) := [[(48,9618918592834003),(15,5971187838901892)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row63 : chunk 63 1 = 1392648617 := by
  have h : tripleChecks 590 63 data63 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 63 data63 h).trans (by decide +kernel)


private def data128 : List (List (Nat × Nat)) := [[(48,8397194352691996),(48,17442822262651572),(32,12576297452384419)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row128 : chunk 128 1 = 3431690919 := by
  have h : tripleChecks 590 128 data128 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 128 data128 h).trans (by decide +kernel)


private def data129 : List (List (Nat × Nat)) := [[(48,8370951183098285),(48,17384967627292003),(33,12880835257523510)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row129 : chunk 129 1 = 3451382604 := by
  have h : tripleChecks 590 129 data129 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 129 data129 h).trans (by decide +kernel)


private def data130 : List (List (Nat × Nat)) := [[(48,8344871534381532),(48,17327202339673324),(34,13180144464534682)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row130 : chunk 130 1 = 3470629811 := by
  have h : tripleChecks 590 130 data130 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 130 data130 h).trans (by decide +kernel)


private def data131 : List (List (Nat × Nat)) := [[(48,8318953882945754),(48,17269217843227140),(35,13474222245578774)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem row131 : chunk 131 1 = 3489404591 := by
  have h : tripleChecks 590 131 data131 := by
    repeat' first | apply And.intro | exact True.intro | decide +kernel
  unfold chunk
  rw [← Landau.weightedTripleChunkCompact_eq]
  exact (tripleChecks_sound 590 131 data131 h).trans (by decide +kernel)


private theorem combineBoundary (chunk : Nat → Nat → Nat)
    (add : ∀ s a b, chunk s (a+b) = chunk s a + chunk (s+a) b)
    (s v0 v1 v2 v3 : Nat)
    (h0 : chunk s 1 = v0) (h1 : chunk (s+1) 1 = v1)
    (h2 : chunk (s+2) 1 = v2) (h3 : chunk (s+3) 1 = v3) :
    chunk s 4 = v0 + v1 + v2 + v3 := by
  have a : chunk s 2 = v0 + v1 := (add s 1 1).trans (congrArg₂ (· + ·) h0 h1)
  have b : chunk (s+2) 2 = v2 + v3 :=
    (add (s+2) 1 1).trans (congrArg₂ (· + ·) h2 h3)
  exact (add s 2 2).trans ((congrArg₂ (· + ·) a b).trans (by omega))

private theorem assembledCore (chunk : Nat → Nat → Nat)
    (chunk_add : ∀ s a b, chunk s (a+b) = chunk s a + chunk (s+a) b)
    (boundary32 : chunk 32 4 = 2035256802)
    (boundary60 : chunk 60 4 = 5358423799)
    (boundary128 : chunk 128 4 = 13843107925)
    (p0 : chunk 0 12 = 332447880)
    (p12 : chunk 12 12 = 2081482934)
    (p24 : chunk 24 12 = 4985450549)
    (p36 : chunk 36 12 = 8599784916)
    (p48 : chunk 48 12 = 12859807567)
    (p60 : chunk 60 12 = 17789258481)
    (p72 : chunk 72 12 = 22908101933)
    (p84 : chunk 84 12 = 27901557557)
    (p96 : chunk 96 12 = 32697546343)
    (p108 : chunk 108 12 = 37038129847)
    (p120 : chunk 120 12 = 40528200319) :
    chunk 0 32 = 5364124561 ∧ chunk 32 32 = 28853273084 ∧
    chunk 64 32 = 63240494172 ∧ chunk 96 32 = 96420768584 := by
  have b24 : chunk 24 8 = 2950193747 := by
    have h : chunk 24 12 = chunk 24 8 + chunk 32 4 := chunk_add 24 8 4
    rw [p24, boundary32] at h
    omega
  have b64 : chunk 64 8 = 12430834682 := by
    have h : chunk 60 12 = chunk 60 4 + chunk 64 8 := chunk_add 60 4 8
    rw [p60, boundary60] at h
    omega
  have b120 : chunk 120 8 = 26685092394 := by
    have h : chunk 120 12 = chunk 120 8 + chunk 128 4 := chunk_add 120 8 4
    rw [p120, boundary128] at h
    omega
  have h0 : chunk 0 32 = chunk 0 12 + (chunk 12 12 + chunk 24 8) :=
    (chunk_add 0 12 20).trans (congrArg (chunk 0 12 + ·) (chunk_add 12 12 8))
  have h32 : chunk 32 32 = chunk 32 4 + (chunk 36 12 + (chunk 48 12 + chunk 60 4)) :=
    (chunk_add 32 4 28).trans (congrArg (chunk 32 4 + ·)
      ((chunk_add 36 12 16).trans (congrArg (chunk 36 12 + ·) (chunk_add 48 12 4))))
  have h64 : chunk 64 32 = chunk 64 8 + (chunk 72 12 + chunk 84 12) :=
    (chunk_add 64 8 24).trans (congrArg (chunk 64 8 + ·) (chunk_add 72 12 12))
  have h96 : chunk 96 32 = chunk 96 12 + (chunk 108 12 + chunk 120 8) :=
    (chunk_add 96 12 20).trans (congrArg (chunk 96 12 + ·) (chunk_add 108 12 8))
  refine ⟨h0.trans ?_, h32.trans ?_, h64.trans ?_, h96.trans ?_⟩
  · rw [p0, p12, b24]
  · rw [boundary32, p36, p48, boundary60]
  · rw [b64, p72, p84]
  · rw [p96, p108, b120]

private theorem assembled
    (p0 : chunk 0 12 = 332447880)
    (p12 : chunk 12 12 = 2081482934)
    (p24 : chunk 24 12 = 4985450549)
    (p36 : chunk 36 12 = 8599784916)
    (p48 : chunk 48 12 = 12859807567)
    (p60 : chunk 60 12 = 17789258481)
    (p72 : chunk 72 12 = 22908101933)
    (p84 : chunk 84 12 = 27901557557)
    (p96 : chunk 96 12 = 32697546343)
    (p108 : chunk 108 12 = 37038129847)
    (p120 : chunk 120 12 = 40528200319) :
    chunk 0 32 = 5364124561 ∧ chunk 32 32 = 28853273084 ∧
    chunk 64 32 = 63240494172 ∧ chunk 96 32 = 96420768584 :=
  assembledCore chunk chunk_add
    (combineBoundary chunk chunk_add 32 _ _ _ _ row32 row33 row34 row35)
    (combineBoundary chunk chunk_add 60 _ _ _ _ row60 row61 row62 row63)
    (combineBoundary chunk chunk_add 128 _ _ _ _ row128 row129 row130 row131)
    p0 p12 p24 p36 p48 p60 p72 p84 p96 p108 p120

end Landau590Assembly

theorem Conjectures.EmberEdisonNumberTheory.Landau590TripleSegments1To128 :
  (Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 0 32 = 5364124561) ∧
  (Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 32 32 = 28853273084) ∧
  (Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 64 32 = 63240494172) ∧
  (Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 96 32 = 96420768584) :=
  Landau590Assembly.assembled
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr0.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr12.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr24.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr36.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr48.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr60.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr72.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr84.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr96.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr108.value
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr120.value
