import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells528Through543
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through559

private theorem join560 : Landau.recursiveCertificateDataRange 1200 300 160 528 32 = ⟨17078721383077, 13801962864325, 32314762586528, 32⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 16 16).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 16) (Landau.recursiveCertificateDataRange 1200 300 160 544 16) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells528Through543, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through559] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells528Through559 : Landau.recursiveCertificateDataRange 1200 300 160 528 32 = ⟨17078721383077, 13801962864325, 32314762586528, 32⟩ := join560
