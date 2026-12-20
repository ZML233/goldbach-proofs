import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell603
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell605
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell592
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell593
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell594
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell595
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell596
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell597
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell598
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell599
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Cell607

/-!
Landau recursive certificate for cells 592 through 607.
The subrange 600 through 602 and the four following singletons are
previously certified. The remaining nine cells use the verified compact
endpoint and fast tail identities, followed by separate kernel checks.
The subdivision into rows follows the approach used in cells 576 through 591.
-/

open Landau

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607 :
    (Landau.recursiveCertificateDataRange 1200 300 160 592 16 = ⟨6878557010841, 7155850862116, 22011528568620, 16⟩) := by
  have first2 : recursiveCertificateDataRange 1200 300 160 592 2 = ⟨891554388891, 892749761336, 2644335865083, 2⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 1 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 1)
      (recursiveCertificateDataRange 1200 300 160 593 1) = _
    rw [Landau.Cells592to607.C592.value, Landau.Cells592to607.C593.value] <;> rfl
  have first3 : recursiveCertificateDataRange 1200 300 160 592 3 = ⟨1333702872184, 1339091587717, 3977588414418, 3⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 2 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 2)
      (recursiveCertificateDataRange 1200 300 160 594 1) = _
    rw [first2, Landau.Cells592to607.C594.value] <;> rfl
  have first4 : recursiveCertificateDataRange 1200 300 160 592 4 = ⟨1773170302019, 1785497237314, 5317959332187, 4⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 3 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 3)
      (recursiveCertificateDataRange 1200 300 160 595 1) = _
    rw [first3, Landau.Cells592to607.C595.value] <;> rfl
  have first5 : recursiveCertificateDataRange 1200 300 160 592 5 = ⟨2210990679479, 2231972522481, 6666534640739, 5⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 4 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 4)
      (recursiveCertificateDataRange 1200 300 160 596 1) = _
    rw [first4, Landau.Cells592to607.C596.value] <;> rfl
  have first6 : recursiveCertificateDataRange 1200 300 160 592 6 = ⟨2646562532929, 2678805523662, 8022483055152, 6⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 5 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 5)
      (recursiveCertificateDataRange 1200 300 160 597 1) = _
    rw [first5, Landau.Cells592to607.C597.value] <;> rfl
  have first7 : recursiveCertificateDataRange 1200 300 160 592 7 = ⟨3079407858595, 3125698486318, 9385683031060, 7⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 6 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 6)
      (recursiveCertificateDataRange 1200 300 160 598 1) = _
    rw [first6, Landau.Cells592to607.C598.value] <;> rfl
  have first8 : recursiveCertificateDataRange 1200 300 160 592 8 = ⟨3510711196564, 3572791858214, 10757237807026, 8⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 7 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 7)
      (recursiveCertificateDataRange 1200 300 160 599 1) = _
    rw [first7, Landau.Cells592to607.C599.value] <;> rfl
  have first11 : recursiveCertificateDataRange 1200 300 160 592 11 = ⟨4790102733112, 4915048847217, 14917588133486, 11⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 8 3).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 8)
      (recursiveCertificateDataRange 1200 300 160 600 3) = _
    rw [first8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602] <;> rfl
  have first12 : recursiveCertificateDataRange 1200 300 160 592 12 = ⟨5212034817254, 5362849633460, 16320053459544, 12⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 11 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 11)
      (recursiveCertificateDataRange 1200 300 160 603 1) = _
    rw [first11, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell603] <;> rfl
  have first13 : recursiveCertificateDataRange 1200 300 160 592 13 = ⟨5632300672020, 5810772923073, 17731129741738, 13⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 12 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 12)
      (recursiveCertificateDataRange 1200 300 160 604 1) = _
    rw [first12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604] <;> rfl
  have first14 : recursiveCertificateDataRange 1200 300 160 592 14 = ⟨6049939667918, 6258954661935, 19149782283839, 14⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 13 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 13)
      (recursiveCertificateDataRange 1200 300 160 605 1) = _
    rw [first13, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell605] <;> rfl
  have first15 : recursiveCertificateDataRange 1200 300 160 592 15 = ⟨6465065980104, 6707311638460, 20576270820940, 15⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 592 14 1).trans ?_
    change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 14)
      (recursiveCertificateDataRange 1200 300 160 606 1) = _
    rw [first14, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606] <;> rfl
  refine (recursiveCertificateDataRange_add 1200 300 160 592 15 1).trans ?_
  change addRecursiveCertificateData (recursiveCertificateDataRange 1200 300 160 592 15)
    (recursiveCertificateDataRange 1200 300 160 607 1) = _
  rw [first15, Landau.Cells592to607.C607.value] <;> rfl
