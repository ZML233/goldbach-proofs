import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair624
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair626
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair628
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair630
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair632
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair634
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair636
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.Pair638

open Landau Grid624

set_option maxRecDepth 10000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639 : (Landau.recursiveCertificateDataRange 1200 300 160 624 16 = ⟨5631431649603, 7226733547415, 26428869750330, 16⟩) := by
  have seg2 : recursiveCertificateDataRange 1200 300 160 624 2 = ⟨740305311354, 901609297111, 3171245610794, 2⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 1 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData cell624 cell625).trans rfl
  have seg3 : recursiveCertificateDataRange 1200 300 160 624 3 = ⟨1107186792616, 1352603042127, 4771186339862, 3⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 2 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg2 cell626).trans rfl
  have seg4 : recursiveCertificateDataRange 1200 300 160 624 4 = ⟨1470888753242, 1803626605770, 6379867347487, 4⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 3 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg3 cell627).trans rfl
  have seg5 : recursiveCertificateDataRange 1200 300 160 624 5 = ⟨1831505450849, 2254804913232, 7997331797517, 5⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 4 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg4 cell628).trans rfl
  have seg6 : recursiveCertificateDataRange 1200 300 160 624 6 = ⟨2190167961899, 2706061131481, 9624862010121, 6⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 5 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg5 cell629).trans rfl
  have seg7 : recursiveCertificateDataRange 1200 300 160 624 7 = ⟨2545978907025, 3157471553061, 11261559307513, 7⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 6 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg6 cell630).trans rfl
  have seg8 : recursiveCertificateDataRange 1200 300 160 624 8 = ⟨2899838367282, 3608968588889, 12908466943882, 8⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 7 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg7 cell631).trans rfl
  have seg9 : recursiveCertificateDataRange 1200 300 160 624 9 = ⟨3250620695375, 4060695815823, 14564391874078, 9⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 8 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg8 cell632).trans rfl
  have seg10 : recursiveCertificateDataRange 1200 300 160 624 10 = ⟨3598242035647, 4512564072913, 16229416182727, 10⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 9 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg9 cell633).trans rfl
  have seg11 : recursiveCertificateDataRange 1200 300 160 624 11 = ⟨3943973762742, 4964639145060, 17904822845350, 11⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 10 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg10 cell634).trans rfl
  have seg12 : recursiveCertificateDataRange 1200 300 160 624 12 = ⟨4286784022794, 5416865000972, 19589714037135, 12⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 11 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg11 cell635).trans rfl
  have seg13 : recursiveCertificateDataRange 1200 300 160 624 13 = ⟨4627614414144, 5869232677842, 21285118933605, 13⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 12 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg12 cell636).trans rfl
  have seg14 : recursiveCertificateDataRange 1200 300 160 624 14 = ⟨4965005009363, 6321532589244, 22989866432777, 14⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 13 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg13 cell637).trans rfl
  have seg15 : recursiveCertificateDataRange 1200 300 160 624 15 = ⟨5299186914126, 6774028349738, 24704003893116, 15⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 14 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg14 cell638).trans rfl
  have seg16 : recursiveCertificateDataRange 1200 300 160 624 16 = ⟨5631431649603, 7226733547415, 26428869750330, 16⟩ := by
    refine (recursiveCertificateDataRange_add 1200 300 160 624 15 1).trans ?_
    exact (congrArg₂ addRecursiveCertificateData seg15 cell639).trans rfl
  exact seg16
