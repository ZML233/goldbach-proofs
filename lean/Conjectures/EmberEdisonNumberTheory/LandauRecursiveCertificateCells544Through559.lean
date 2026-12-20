import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell547
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell548
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell549
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell550
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell551
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell552
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell553
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell554
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell555
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell556
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell557
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell558
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell559

private theorem join548 : Landau.recursiveCertificateDataRange 1200 300 160 544 4 = ⟨2125188905826, 1729069079881, 4078769457450, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 3 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 3) (Landau.recursiveCertificateDataRange 1200 300 160 547 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell547] <;> rfl

private theorem join549 : Landau.recursiveCertificateDataRange 1200 300 160 544 5 = ⟨2651737110648, 2161801385782, 5112075274427, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 4 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 4) (Landau.recursiveCertificateDataRange 1200 300 160 548 1) = _
  rw [join548, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell548] <;> rfl

private theorem join550 : Landau.recursiveCertificateDataRange 1200 300 160 544 6 = ⟨3177270203584, 2594929138373, 6151583395927, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 5 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 5) (Landau.recursiveCertificateDataRange 1200 300 160 549 1) = _
  rw [join549, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell549] <;> rfl

private theorem join551 : Landau.recursiveCertificateDataRange 1200 300 160 544 7 = ⟨3700749570808, 3028209418108, 7196539563054, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 6 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 6) (Landau.recursiveCertificateDataRange 1200 300 160 550 1) = _
  rw [join550, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell550] <;> rfl

private theorem join552 : Landau.recursiveCertificateDataRange 1200 300 160 544 8 = ⟨4222502157760, 3461923223601, 8247031450715, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 7 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 7) (Landau.recursiveCertificateDataRange 1200 300 160 551 1) = _
  rw [join551, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell551] <;> rfl

private theorem join553 : Landau.recursiveCertificateDataRange 1200 300 160 544 9 = ⟨4743192325214, 3896008800626, 9303827197701, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 8 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 8) (Landau.recursiveCertificateDataRange 1200 300 160 552 1) = _
  rw [join552, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell552] <;> rfl

private theorem join554 : Landau.recursiveCertificateDataRange 1200 300 160 544 10 = ⟨5262009605828, 4330466765637, 10366158041629, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 9 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 9) (Landau.recursiveCertificateDataRange 1200 300 160 553 1) = _
  rw [join553, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell553] <;> rfl

private theorem join555 : Landau.recursiveCertificateDataRange 1200 300 160 544 11 = ⟨5778781608360, 4765147888489, 11434043443081, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 10 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 10) (Landau.recursiveCertificateDataRange 1200 300 160 554 1) = _
  rw [join554, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell554] <;> rfl

private theorem join556 : Landau.recursiveCertificateDataRange 1200 300 160 544 12 = ⟨6294531656375, 5200267970861, 12508333848616, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 11 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 11) (Landau.recursiveCertificateDataRange 1200 300 160 555 1) = _
  rw [join555, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell555] <;> rfl

private theorem join557 : Landau.recursiveCertificateDataRange 1200 300 160 544 13 = ⟨6808531262858, 5635835311745, 13588335701999, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 12 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 12) (Landau.recursiveCertificateDataRange 1200 300 160 556 1) = _
  rw [join556, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell556] <;> rfl

private theorem join558 : Landau.recursiveCertificateDataRange 1200 300 160 544 14 = ⟨7320448284412, 6071628413951, 14673981894819, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 13 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 13) (Landau.recursiveCertificateDataRange 1200 300 160 557 1) = _
  rw [join557, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell557] <;> rfl

private theorem join559 : Landau.recursiveCertificateDataRange 1200 300 160 544 15 = ⟨7831320259850, 6507849849771, 15766151241552, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 14 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 14) (Landau.recursiveCertificateDataRange 1200 300 160 558 1) = _
  rw [join558, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell558] <;> rfl

private theorem join560 : Landau.recursiveCertificateDataRange 1200 300 160 544 16 = ⟨8340231094068, 6944438362870, 16864033065065, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 15 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 544 15) (Landau.recursiveCertificateDataRange 1200 300 160 559 1) = _
  rw [join559, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell559] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through559 : Landau.recursiveCertificateDataRange 1200 300 160 544 16 = ⟨8340231094068, 6944438362870, 16864033065065, 16⟩ := join560
