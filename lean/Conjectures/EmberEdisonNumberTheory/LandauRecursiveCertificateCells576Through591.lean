import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell576
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell577
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell579
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell580
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell581
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell582
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell583
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell585
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell586
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell587
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell588
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell589
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591

private theorem join577 : Landau.recursiveCertificateDataRange 1200 300 160 576 2 = ⟨954640055425, 883796401992, 2418384947374, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 1 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 1) (Landau.recursiveCertificateDataRange 1200 300 160 577 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell576, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell577] <;> rfl

private theorem join578 : Landau.recursiveCertificateDataRange 1200 300 160 576 3 = ⟨1428625163065, 1326038866123, 3637287269961, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 2 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 2) (Landau.recursiveCertificateDataRange 1200 300 160 578 1) = _
  rw [join577, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578] <;> rfl

private theorem join579 : Landau.recursiveCertificateDataRange 1200 300 160 576 4 = ⟨1901381203960, 1768649119195, 4863586649141, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 3 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 3) (Landau.recursiveCertificateDataRange 1200 300 160 579 1) = _
  rw [join578, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell579] <;> rfl

private theorem join580 : Landau.recursiveCertificateDataRange 1200 300 160 576 5 = ⟨2371784227496, 2211481028542, 6096356652550, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 4 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 4) (Landau.recursiveCertificateDataRange 1200 300 160 580 1) = _
  rw [join579, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell580] <;> rfl

private theorem join581 : Landau.recursiveCertificateDataRange 1200 300 160 576 6 = ⟨2839864437140, 2654574424991, 7335639414810, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 5 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 5) (Landau.recursiveCertificateDataRange 1200 300 160 581 1) = _
  rw [join580, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell581] <;> rfl

private theorem join582 : Landau.recursiveCertificateDataRange 1200 300 160 576 7 = ⟨3306592582856, 3097949741033, 8582437396692, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 6 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 6) (Landau.recursiveCertificateDataRange 1200 300 160 582 1) = _
  rw [join581, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell582.value] <;> rfl

private theorem join583 : Landau.recursiveCertificateDataRange 1200 300 160 576 8 = ⟨3771142715634, 3541594071546, 9835990081310, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 7 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 7) (Landau.recursiveCertificateDataRange 1200 300 160 583 1) = _
  rw [join582, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell583.value] <;> rfl

private theorem join584 : Landau.recursiveCertificateDataRange 1200 300 160 576 9 = ⟨4233353269868, 3985520023242, 11096176210552, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 8 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 8) (Landau.recursiveCertificateDataRange 1200 300 160 584 1) = _
  rw [join583, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584.value] <;> rfl

private theorem join585 : Landau.recursiveCertificateDataRange 1200 300 160 576 10 = ⟨4694334250811, 4429857335739, 12364029354584, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 9 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 9) (Landau.recursiveCertificateDataRange 1200 300 160 585 1) = _
  rw [join584, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell585] <;> rfl

private theorem join586 : Landau.recursiveCertificateDataRange 1200 300 160 576 11 = ⟨5152878251012, 4874395283618, 13638606530619, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 10 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 10) (Landau.recursiveCertificateDataRange 1200 300 160 586 1) = _
  rw [join585, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell586] <;> rfl

private theorem join587 : Landau.recursiveCertificateDataRange 1200 300 160 576 12 = ⟨5609245567475, 5319253288924, 14920102709524, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 11 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 11) (Landau.recursiveCertificateDataRange 1200 300 160 587 1) = _
  rw [join586, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell587] <;> rfl

private theorem join588 : Landau.recursiveCertificateDataRange 1200 300 160 576 13 = ⟨6064283464108, 5764445368533, 16209405635553, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 12 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 12) (Landau.recursiveCertificateDataRange 1200 300 160 588 1) = _
  rw [join587, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell588] <;> rfl

private theorem join589 : Landau.recursiveCertificateDataRange 1200 300 160 576 14 = ⟨6517112977672, 6210105696785, 17505557072705, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 13 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 13) (Landau.recursiveCertificateDataRange 1200 300 160 589 1) = _
  rw [join588, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell589] <;> rfl

private theorem join590 : Landau.recursiveCertificateDataRange 1200 300 160 576 15 = ⟨6967257078203, 6655782161933, 18808587412174, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 14 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 14) (Landau.recursiveCertificateDataRange 1200 300 160 590 1) = _
  rw [join589, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590.value] <;> rfl

private theorem join591 : Landau.recursiveCertificateDataRange 1200 300 160 576 16 = ⟨7416114748042, 7101847129005, 20119578992279, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 15 1).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 576 15) (Landau.recursiveCertificateDataRange 1200 300 160 591 1) = _
  rw [join590, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591.value] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591 : (Landau.recursiveCertificateDataRange 1200 300 160 576 16 = ⟨7416114748042, 7101847129005, 20119578992279, 16⟩) := by
  exact join591
