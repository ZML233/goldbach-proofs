import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell656
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell657
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell658
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell659
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell660
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell661
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell662
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell663
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell664
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell665
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell666
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell667
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell668
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell669
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell670
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell671

private theorem join656 : Landau.recursiveCertificateDataRange 1200 300 160 656 1 = ⟨281752069488, 452709818751, 1906205997670, 1⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 0 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 0) (Landau.recursiveCertificateDataRange 1200 300 160 656 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell656.value] <;> rfl

private theorem join657 : Landau.recursiveCertificateDataRange 1200 300 160 656 2 = ⟨559787132815, 905461172207, 3823093261142, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 1 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 1) (Landau.recursiveCertificateDataRange 1200 300 160 657 1) = _
  rw [join656, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell657.value] <;> rfl

private theorem join658 : Landau.recursiveCertificateDataRange 1200 300 160 656 3 = ⟨834165619716, 1358331286126, 5750738779725, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 2 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 2) (Landau.recursiveCertificateDataRange 1200 300 160 658 1) = _
  rw [join657, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell658.value] <;> rfl

private theorem join659 : Landau.recursiveCertificateDataRange 1200 300 160 656 4 = ⟨1106144506300, 1811238100210, 7690576143224, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 3 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 3) (Landau.recursiveCertificateDataRange 1200 300 160 659 1) = _
  rw [join658, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell659.value] <;> rfl

private theorem join660 : Landau.recursiveCertificateDataRange 1200 300 160 656 5 = ⟨1374768335360, 2264292566833, 9641634271363, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 4 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 4) (Landau.recursiveCertificateDataRange 1200 300 160 660 1) = _
  rw [join659, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell660.value] <;> rfl

private theorem join661 : Landau.recursiveCertificateDataRange 1200 300 160 656 6 = ⟨1640913309382, 2717317184572, 11605062980909, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 5 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 5) (Landau.recursiveCertificateDataRange 1200 300 160 661 1) = _
  rw [join660, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell661.value] <;> rfl

private theorem join662 : Landau.recursiveCertificateDataRange 1200 300 160 656 7 = ⟨1903361021245, 3170504905067, 13579547815995, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 6 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 6) (Landau.recursiveCertificateDataRange 1200 300 160 662 1) = _
  rw [join661, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell662.value] <;> rfl

private theorem join663 : Landau.recursiveCertificateDataRange 1200 300 160 656 8 = ⟨2161878940691, 3623659600280, 15565150076645, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 7 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 7) (Landau.recursiveCertificateDataRange 1200 300 160 663 1) = _
  rw [join662, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell663.value] <;> rfl

private theorem join664 : Landau.recursiveCertificateDataRange 1200 300 160 656 9 = ⟨2417916146857, 4076837278280, 17563361342256, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 8 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 8) (Landau.recursiveCertificateDataRange 1200 300 160 664 1) = _
  rw [join663, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell664.value] <;> rfl

private theorem join665 : Landau.recursiveCertificateDataRange 1200 300 160 656 10 = ⟨2670575622224, 4530227778693, 19573194078209, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 9 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 9) (Landau.recursiveCertificateDataRange 1200 300 160 665 1) = _
  rw [join664, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell665.value] <;> rfl

private theorem join666 : Landau.recursiveCertificateDataRange 1200 300 160 656 11 = ⟨2920327716438, 4983248897159, 21595800983580, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 10 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 10) (Landau.recursiveCertificateDataRange 1200 300 160 666 1) = _
  rw [join665, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell666.value] <;> rfl

private theorem join667 : Landau.recursiveCertificateDataRange 1200 300 160 656 12 = ⟨3165918935665, 5436075184792, 23629854988946, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 11 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 11) (Landau.recursiveCertificateDataRange 1200 300 160 667 1) = _
  rw [join666, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell667.value] <;> rfl

private theorem join668 : Landau.recursiveCertificateDataRange 1200 300 160 656 13 = ⟨3407325863011, 5888721464902, 25675419667744, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 12 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 12) (Landau.recursiveCertificateDataRange 1200 300 160 668 1) = _
  rw [join667, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell668.value] <;> rfl

private theorem join669 : Landau.recursiveCertificateDataRange 1200 300 160 656 14 = ⟨3645977910242, 6341208340608, 27734006489563, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 13 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 13) (Landau.recursiveCertificateDataRange 1200 300 160 669 1) = _
  rw [join668, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell669.value] <;> rfl

private theorem join670 : Landau.recursiveCertificateDataRange 1200 300 160 656 15 = ⟨3880921953838, 6793681186244, 29804620472464, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 14 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 14) (Landau.recursiveCertificateDataRange 1200 300 160 670 1) = _
  rw [join669, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell670.value] <;> rfl

private theorem join671 : Landau.recursiveCertificateDataRange 1200 300 160 656 16 = ⟨4113156629892, 7246054934029, 31888449699795, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 656 15 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 656 15) (Landau.recursiveCertificateDataRange 1200 300 160 671 1) = _
  rw [join670, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell671.value] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671 : (Landau.recursiveCertificateDataRange 1200 300 160 656 16 = ⟨4113156629892, 7246054934029, 31888449699795, 16⟩) := by
  exact join671
