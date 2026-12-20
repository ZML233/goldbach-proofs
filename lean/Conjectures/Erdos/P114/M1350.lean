import Conjectures.Erdos.P114.M1317
open Inclusion
namespace EHP.TrigTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry000 : Interval Dyadic × Interval Dyadic := (.singleton 0, .singleton 1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid000 : TrigWitnessValid 0 entry000 := trigWitness_zero
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry001 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 14148120384212744 60) (Dyadic.ofIntWithPrec 14148120384212745 60)), (.Icc (Dyadic.ofIntWithPrec 1152834691737939371 60) (Dyadic.ofIntWithPrec 1152834691737939372 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step001 : trigWitnessStepCheck entry000 entry001 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid001 : TrigWitnessValid 1 entry001 :=
  trigWitness_step 0 entry000 entry001 valid000 step001
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry002 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 28294110113536502 60) (Dyadic.ofIntWithPrec 28294110113536506 60)), (.Icc (Dyadic.ofIntWithPrec 1152574266204915291 60) (Dyadic.ofIntWithPrec 1152574266204915295 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step002 : trigWitnessStepCheck entry001 entry002 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid002 : TrigWitnessValid 2 entry002 :=
  trigWitness_step 1 entry001 entry002 valid001 step002
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry003 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 42435838853951077 60) (Dyadic.ofIntWithPrec 42435838853951084 60)), (.Icc (Dyadic.ofIntWithPrec 1152140267226902090 60) (Dyadic.ofIntWithPrec 1152140267226902097 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step003 : trigWitnessStepCheck entry002 entry003 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid003 : TrigWitnessValid 3 entry003 :=
  trigWitness_step 2 entry002 entry003 valid002 step003
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry004 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 56571176913125529 60) (Dyadic.ofIntWithPrec 56571176913125539 60)), (.Icc (Dyadic.ofIntWithPrec 1151532760162549484 60) (Dyadic.ofIntWithPrec 1151532760162549494 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step004 : trigWitnessStepCheck entry003 entry004 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid004 : TrigWitnessValid 4 entry004 :=
  trigWitness_step 3 entry003 entry004 valid003 step004
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry005 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 70697995561142007 60) (Dyadic.ofIntWithPrec 70697995561142020 60)), (.Icc (Dyadic.ofIntWithPrec 1150751836500186776 60) (Dyadic.ofIntWithPrec 1150751836500186789 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step005 : trigWitnessStepCheck entry004 entry005 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid005 : TrigWitnessValid 5 entry005 :=
  trigWitness_step 4 entry004 entry005 valid004 step005
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry006 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 84814167351074642 60) (Dyadic.ofIntWithPrec 84814167351074659 60)), (.Icc (Dyadic.ofIntWithPrec 1149797613844045057 60) (Dyadic.ofIntWithPrec 1149797613844045073 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step006 : trigWitnessStepCheck entry005 entry006 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid006 : TrigWitnessValid 6 entry006 :=
  trigWitness_step 5 entry005 entry006 valid005 step006
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry007 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 98917566439375231 60) (Dyadic.ofIntWithPrec 98917566439375251 60)), (.Icc (Dyadic.ofIntWithPrec 1148670235896546434 60) (Dyadic.ofIntWithPrec 1148670235896546453 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step007 : trigWitnessStepCheck entry006 entry007 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid007 : TrigWitnessValid 7 entry007 :=
  trigWitness_step 6 entry006 entry007 valid006 step007
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry008 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 113006068906017455 60) (Dyadic.ofIntWithPrec 113006068906017478 60)), (.Icc (Dyadic.ofIntWithPrec 1147369872436662978 60) (Dyadic.ofIntWithPrec 1147369872436663000 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step008 : trigWitnessStepCheck entry007 entry008 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid008 : TrigWitnessValid 8 entry008 :=
  trigWitness_step 7 entry007 entry008 valid007 step008
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry009 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 127077553074351422 60) (Dyadic.ofIntWithPrec 127077553074351448 60)), (.Icc (Dyadic.ofIntWithPrec 1145896719294348635 60) (Dyadic.ofIntWithPrec 1145896719294348660 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step009 : trigWitnessStepCheck entry008 entry009 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid009 : TrigWitnessValid 9 entry009 :=
  trigWitness_step 8 entry008 entry009 valid008 step009
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry010 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 141129899830620368 60) (Dyadic.ofIntWithPrec 141129899830620397 60)), (.Icc (Dyadic.ofIntWithPrec 1144250998321047955 60) (Dyadic.ofIntWithPrec 1144250998321047983 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step010 : trigWitnessStepCheck entry009 entry010 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid010 : TrigWitnessValid 10 entry010 :=
  trigWitness_step 9 entry009 entry010 valid009 step010
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry011 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 155160992943091393 60) (Dyadic.ofIntWithPrec 155160992943091425 60)), (.Icc (Dyadic.ofIntWithPrec 1142432957356286079 60) (Dyadic.ofIntWithPrec 1142432957356286111 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step011 : trigWitnessStepCheck entry010 entry011 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid011 : TrigWitnessValid 11 entry011 :=
  trigWitness_step 10 entry010 entry011 valid010 step011
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry012 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 169168719380752174 60) (Dyadic.ofIntWithPrec 169168719380752209 60)), (.Icc (Dyadic.ofIntWithPrec 1140442870190345020 60) (Dyadic.ofIntWithPrec 1140442870190345055 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step012 : trigWitnessStepCheck entry011 entry012 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid012 : TrigWitnessValid 12 entry012 :=
  trigWitness_step 11 entry011 entry012 valid011 step012
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry013 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 183150969631525666 60) (Dyadic.ofIntWithPrec 183150969631525706 60)), (.Icc (Dyadic.ofIntWithPrec 1138281036523031853 60) (Dyadic.ofIntWithPrec 1138281036523031892 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step013 : trigWitnessStepCheck entry012 entry013 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid013 : TrigWitnessValid 13 entry013 :=
  trigWitness_step 12 entry012 entry013 valid012 step013
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry014 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 197105638019954863 60) (Dyadic.ofIntWithPrec 197105638019954907 60)), (.Icc (Dyadic.ofIntWithPrec 1135947781918545026 60) (Dyadic.ofIntWithPrec 1135947781918545069 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step014 : trigWitnessStepCheck entry013 entry014 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid014 : TrigWitnessValid 14 entry014 :=
  trigWitness_step 13 entry013 entry014 valid013 step014
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry015 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 211030623024309771 60) (Dyadic.ofIntWithPrec 211030623024309819 60)), (.Icc (Dyadic.ofIntWithPrec 1133443457756445590 60) (Dyadic.ofIntWithPrec 1133443457756445636 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step015 : trigWitnessStepCheck entry014 entry015 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid015 : TrigWitnessValid 15 entry015 :=
  trigWitness_step 14 entry014 entry015 valid014 step015
end EHP.TrigTable
