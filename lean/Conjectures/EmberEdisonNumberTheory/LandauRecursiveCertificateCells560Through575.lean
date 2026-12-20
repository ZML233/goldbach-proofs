import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell560
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell561
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell562
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell563
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell564
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell565
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell566
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell567
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell568
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell569
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell570
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell571
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell572
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell573
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell574
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell575

private theorem join562 : Landau.recursiveCertificateDataRange 1200 300 160 560 2 = ⟨1013110960679, 874469315286, 2214060961567, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 1) (Landau.recursiveCertificateDataRange 1200 300 160 561 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell560, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell561] <;> rfl

private theorem join563 : Landau.recursiveCertificateDataRange 1200 300 160 560 3 = ⟨1517124206711, 1312282821727, 3330210426834, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 2 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 2) (Landau.recursiveCertificateDataRange 1200 300 160 562 1) = _
  rw [join562, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell562] <;> rfl

private theorem join564 : Landau.recursiveCertificateDataRange 1200 300 160 560 4 = ⟨2019186290870, 1750540731599, 4452184850851, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 3 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 3) (Landau.recursiveCertificateDataRange 1200 300 160 563 1) = _
  rw [join563, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell563] <;> rfl

private theorem join565 : Landau.recursiveCertificateDataRange 1200 300 160 560 5 = ⟨2519962671049, 2189029900412, 5580908602293, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 4 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 4) (Landau.recursiveCertificateDataRange 1200 300 160 564 1) = _
  rw [join564, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell564] <;> rfl

private theorem join566 : Landau.recursiveCertificateDataRange 1200 300 160 560 6 = ⟨3018937756735, 2628019415160, 6715643099747, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 5 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 5) (Landau.recursiveCertificateDataRange 1200 300 160 565 1) = _
  rw [join565, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell565] <;> rfl

private theorem join567 : Landau.recursiveCertificateDataRange 1200 300 160 560 7 = ⟨3515926497346, 3067454343504, 7856304652754, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 6 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 6) (Landau.recursiveCertificateDataRange 1200 300 160 566 1) = _
  rw [join566, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell566] <;> rfl

private theorem join568 : Landau.recursiveCertificateDataRange 1200 300 160 560 8 = ⟨4011649392145, 3507156641804, 9003838567246, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 7 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 7) (Landau.recursiveCertificateDataRange 1200 300 160 567 1) = _
  rw [join567, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell567] <;> rfl

private theorem join569 : Landau.recursiveCertificateDataRange 1200 300 160 560 9 = ⟨4505374566182, 3947292852994, 10157393525578, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 8 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 8) (Landau.recursiveCertificateDataRange 1200 300 160 568 1) = _
  rw [join568, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell568] <;> rfl

private theorem join570 : Landau.recursiveCertificateDataRange 1200 300 160 560 10 = ⟨4997166336612, 4387840612431, 11317103650529, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 9 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 9) (Landau.recursiveCertificateDataRange 1200 300 160 569 1) = _
  rw [join569, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell569] <;> rfl

private theorem join571 : Landau.recursiveCertificateDataRange 1200 300 160 560 11 = ⟨5487236444320, 4828217644556, 12483810743163, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 10 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 10) (Landau.recursiveCertificateDataRange 1200 300 160 570 1) = _
  rw [join570, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell570] <;> rfl

private theorem join572 : Landau.recursiveCertificateDataRange 1200 300 160 560 12 = ⟨5975020266096, 5268773956071, 13656648304488, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 11 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 11) (Landau.recursiveCertificateDataRange 1200 300 160 571 1) = _
  rw [join571, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell571] <;> rfl

private theorem join573 : Landau.recursiveCertificateDataRange 1200 300 160 560 13 = ⟨6460480623320, 5709495156970, 14835642025887, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 12 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 12) (Landau.recursiveCertificateDataRange 1200 300 160 572 1) = _
  rw [join572, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell572] <;> rfl

private theorem join574 : Landau.recursiveCertificateDataRange 1200 300 160 560 14 = ⟨6944609635596, 6150456549799, 16021757557206, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 13 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 13) (Landau.recursiveCertificateDataRange 1200 300 160 573 1) = _
  rw [join573, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell573] <;> rfl

private theorem join575 : Landau.recursiveCertificateDataRange 1200 300 160 560 15 = ⟨7426629020409, 6591678898852, 17214245039521, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 14 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 14) (Landau.recursiveCertificateDataRange 1200 300 160 574 1) = _
  rw [join574, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell574] <;> rfl

private theorem join576 : Landau.recursiveCertificateDataRange 1200 300 160 560 16 = ⟨7906367385976, 7033143112057, 18413001719423, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 560 15 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 560 15) (Landau.recursiveCertificateDataRange 1200 300 160 575 1) = _
  rw [join575, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell575] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells560Through575 : Landau.recursiveCertificateDataRange 1200 300 160 560 16 = ⟨7906367385976, 7033143112057, 18413001719423, 16⟩ := join576
