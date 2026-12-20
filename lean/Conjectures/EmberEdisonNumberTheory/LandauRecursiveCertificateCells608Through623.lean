import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C610
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C611
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623

private theorem seg1 : Landau.recursiveCertificateDataRange 1200 300 160 608 1 = ⟨410817946083, 448781162393, 1442992763912, 1⟩ :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608.val

private theorem seg2 : Landau.recursiveCertificateDataRange 1200 300 160 608 2 = ⟨818937608079, 897806887592, 2893756503964, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 1 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 1) (Landau.recursiveCertificateDataRange 1200 300 160 609 1) = _
  rw [seg1, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609.val]
  rfl

private theorem seg3 : Landau.recursiveCertificateDataRange 1200 300 160 608 3 = ⟨1225476260611, 1347084948247, 4353464992464, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 2 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 2) (Landau.recursiveCertificateDataRange 1200 300 160 610 1) = _
  rw [seg2, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C610.val]
  rfl

private theorem seg4 : Landau.recursiveCertificateDataRange 1200 300 160 608 4 = ⟨1629263778217, 1796374236271, 5821253973525, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 3 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 3) (Landau.recursiveCertificateDataRange 1200 300 160 611 1) = _
  rw [seg3, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C611.val]
  rfl

private theorem seg5 : Landau.recursiveCertificateDataRange 1200 300 160 608 5 = ⟨2030448739083, 2246049810427, 7296962223430, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 4 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 4) (Landau.recursiveCertificateDataRange 1200 300 160 612 1) = _
  rw [seg4, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612.val]
  rfl

private theorem seg6 : Landau.recursiveCertificateDataRange 1200 300 160 608 6 = ⟨2429927807799, 2695882704663, 8781781130191, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 5 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 5) (Landau.recursiveCertificateDataRange 1200 300 160 613 1) = _
  rw [seg5, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613.val]
  rfl

private theorem seg7 : Landau.recursiveCertificateDataRange 1200 300 160 608 7 = ⟨2826700193940, 3146019429526, 10274629655118, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 6 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 6) (Landau.recursiveCertificateDataRange 1200 300 160 614 1) = _
  rw [seg6, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614.val]
  rfl

private theorem seg8 : Landau.recursiveCertificateDataRange 1200 300 160 608 8 = ⟨3221732561120, 3596301611822, 11776699606393, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 7 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 7) (Landau.recursiveCertificateDataRange 1200 300 160 615 1) = _
  rw [seg7, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615.val]
  rfl

private theorem seg9 : Landau.recursiveCertificateDataRange 1200 300 160 608 9 = ⟨3614257093178, 4046877777166, 13287141927364, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 8 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 8) (Landau.recursiveCertificateDataRange 1200 300 160 616 1) = _
  rw [seg8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616.val]
  rfl

private theorem seg10 : Landau.recursiveCertificateDataRange 1200 300 160 608 10 = ⟨4003798101574, 4497529255211, 14805767403826, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 9 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 9) (Landau.recursiveCertificateDataRange 1200 300 160 617 1) = _
  rw [seg9, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617.val]
  rfl

private theorem seg11 : Landau.recursiveCertificateDataRange 1200 300 160 608 11 = ⟨4391166217431, 4947925677624, 16333785362270, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 10 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 10) (Landau.recursiveCertificateDataRange 1200 300 160 618 1) = _
  rw [seg10, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618.val]
  rfl

private theorem seg12 : Landau.recursiveCertificateDataRange 1200 300 160 608 12 = ⟨4775478009543, 5398349349536, 17870098921575, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 11 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 11) (Landau.recursiveCertificateDataRange 1200 300 160 619 1) = _
  rw [seg11, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619.val]
  rfl

private theorem seg13 : Landau.recursiveCertificateDataRange 1200 300 160 608 13 = ⟨5156809676422, 5848666636682, 19414987303018, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 12 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 12) (Landau.recursiveCertificateDataRange 1200 300 160 620 1) = _
  rw [seg12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620.val]
  rfl

private theorem seg14 : Landau.recursiveCertificateDataRange 1200 300 160 608 14 = ⟨5536413306780, 6299189900066, 20969460159955, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 13 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 13) (Landau.recursiveCertificateDataRange 1200 300 160 621 1) = _
  rw [seg13, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621.val]
  rfl

private theorem seg15 : Landau.recursiveCertificateDataRange 1200 300 160 608 15 = ⟨5912756485439, 6749602965133, 22532371720598, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 14 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 14) (Landau.recursiveCertificateDataRange 1200 300 160 622 1) = _
  rw [seg14, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622.val]
  rfl

private theorem seg16 : Landau.recursiveCertificateDataRange 1200 300 160 608 16 = ⟨6287416857610, 7200291262427, 24104985216126, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 608 15 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 608 15) (Landau.recursiveCertificateDataRange 1200 300 160 623 1) = _
  rw [seg15, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623.val]
  rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623 : (Landau.recursiveCertificateDataRange 1200 300 160 608 16 = ⟨6287416857610, 7200291262427, 24104985216126, 16⟩) := by
  exact seg16
