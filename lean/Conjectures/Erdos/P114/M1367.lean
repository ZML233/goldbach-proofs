import Conjectures.Erdos.P114.M1366
open Inclusion
namespace EHP.TrigTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry256 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-2746) 60) (Dyadic.ofIntWithPrec 2907 60)), (.Icc (Dyadic.ofIntWithPrec (-1152921504606849743) 60) (Dyadic.ofIntWithPrec (-1152921504606844081) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step256 : trigWitnessStepCheck entry255 entry256 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid256 : TrigWitnessValid 256 entry256 :=
  trigWitness_step 255 entry255 entry256 valid255 step256
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry257 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-14148120384215525) 60) (Dyadic.ofIntWithPrec (-14148120384209801) 60)), (.Icc (Dyadic.ofIntWithPrec (-1152834691737942175) 60) (Dyadic.ofIntWithPrec (-1152834691737936442) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step257 : trigWitnessStepCheck entry256 entry257 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid257 : TrigWitnessValid 257 entry257 :=
  trigWitness_step 256 entry256 entry257 valid256 step257
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry258 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-28294110113539319) 60) (Dyadic.ofIntWithPrec (-28294110113533523) 60)), (.Icc (Dyadic.ofIntWithPrec (-1152574266204918134) 60) (Dyadic.ofIntWithPrec (-1152574266204912328) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step258 : trigWitnessStepCheck entry257 entry258 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid258 : TrigWitnessValid 258 entry258 :=
  trigWitness_step 257 entry257 entry258 valid257 step258
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry259 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-42435838853953932) 60) (Dyadic.ofIntWithPrec (-42435838853948062) 60)), (.Icc (Dyadic.ofIntWithPrec (-1152140267226904973) 60) (Dyadic.ofIntWithPrec (-1152140267226899093) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step259 : trigWitnessStepCheck entry258 entry259 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid259 : TrigWitnessValid 259 entry259 :=
  trigWitness_step 258 entry258 entry259 valid258 step259
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry260 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-56571176913128423) 60) (Dyadic.ofIntWithPrec (-56571176913122479) 60)), (.Icc (Dyadic.ofIntWithPrec (-1151532760162552407) 60) (Dyadic.ofIntWithPrec (-1151532760162546452) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step260 : trigWitnessStepCheck entry259 entry260 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid260 : TrigWitnessValid 260 entry260 :=
  trigWitness_step 259 entry259 entry260 valid259 step260
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry261 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-70697995561144940) 60) (Dyadic.ofIntWithPrec (-70697995561138921) 60)), (.Icc (Dyadic.ofIntWithPrec (-1150751836500189740) 60) (Dyadic.ofIntWithPrec (-1150751836500183710) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step261 : trigWitnessStepCheck entry260 entry261 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid261 : TrigWitnessValid 261 entry261 :=
  trigWitness_step 260 entry260 entry261 valid260 step261
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry262 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-84814167351077615) 60) (Dyadic.ofIntWithPrec (-84814167351071519) 60)), (.Icc (Dyadic.ofIntWithPrec (-1149797613844048062) 60) (Dyadic.ofIntWithPrec (-1149797613844041955) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step262 : trigWitnessStepCheck entry261 entry262 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid262 : TrigWitnessValid 262 entry262 :=
  trigWitness_step 261 entry261 entry262 valid261 step262
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry263 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-98917566439378244) 60) (Dyadic.ofIntWithPrec (-98917566439372071) 60)), (.Icc (Dyadic.ofIntWithPrec (-1148670235896549480) 60) (Dyadic.ofIntWithPrec (-1148670235896543296) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step263 : trigWitnessStepCheck entry262 entry263 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid263 : TrigWitnessValid 263 entry263 :=
  trigWitness_step 262 entry262 entry263 valid262 step263
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry264 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-113006068906020509) 60) (Dyadic.ofIntWithPrec (-113006068906014257) 60)), (.Icc (Dyadic.ofIntWithPrec (-1147369872436666066) 60) (Dyadic.ofIntWithPrec (-1147369872436659804) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step264 : trigWitnessStepCheck entry263 entry264 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid264 : TrigWitnessValid 264 entry264 :=
  trigWitness_step 263 entry263 entry264 valid263 step264
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry265 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-127077553074354517) 60) (Dyadic.ofIntWithPrec (-127077553074348185) 60)), (.Icc (Dyadic.ofIntWithPrec (-1145896719294351766) 60) (Dyadic.ofIntWithPrec (-1145896719294345425) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step265 : trigWitnessStepCheck entry264 entry265 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid265 : TrigWitnessValid 265 entry265 :=
  trigWitness_step 264 entry264 entry265 valid264 step265
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry266 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-141129899830623505) 60) (Dyadic.ofIntWithPrec (-141129899830617092) 60)), (.Icc (Dyadic.ofIntWithPrec (-1144250998321051129) 60) (Dyadic.ofIntWithPrec (-1144250998321044707) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step266 : trigWitnessStepCheck entry265 entry266 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid266 : TrigWitnessValid 266 entry266 :=
  trigWitness_step 265 entry265 entry266 valid265 step266
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry267 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-155160992943094570) 60) (Dyadic.ofIntWithPrec (-155160992943088077) 60)), (.Icc (Dyadic.ofIntWithPrec (-1142432957356289297) 60) (Dyadic.ofIntWithPrec (-1142432957356282793) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step267 : trigWitnessStepCheck entry266 entry267 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid267 : TrigWitnessValid 267 entry267 :=
  trigWitness_step 266 entry266 entry267 valid266 step267
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry268 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-169168719380755393) 60) (Dyadic.ofIntWithPrec (-169168719380748818) 60)), (.Icc (Dyadic.ofIntWithPrec (-1140442870190348282) 60) (Dyadic.ofIntWithPrec (-1140442870190341696) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step268 : trigWitnessStepCheck entry267 entry268 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid268 : TrigWitnessValid 268 entry268 :=
  trigWitness_step 267 entry267 entry268 valid267 step268
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry269 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-183150969631528928) 60) (Dyadic.ofIntWithPrec (-183150969631522271) 60)), (.Icc (Dyadic.ofIntWithPrec (-1138281036523035159) 60) (Dyadic.ofIntWithPrec (-1138281036523028490) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step269 : trigWitnessStepCheck entry268 entry269 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid269 : TrigWitnessValid 269 entry269 :=
  trigWitness_step 268 entry268 entry269 valid268 step269
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry270 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-197105638019958168) 60) (Dyadic.ofIntWithPrec (-197105638019951427) 60)), (.Icc (Dyadic.ofIntWithPrec (-1135947781918548378) 60) (Dyadic.ofIntWithPrec (-1135947781918541624) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step270 : trigWitnessStepCheck entry269 entry270 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid270 : TrigWitnessValid 270 entry270 :=
  trigWitness_step 269 entry269 entry270 valid269 step270
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def entry271 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec (-211030623024313120) 60) (Dyadic.ofIntWithPrec (-211030623024306293) 60)), (.Icc (Dyadic.ofIntWithPrec (-1133443457756448988) 60) (Dyadic.ofIntWithPrec (-1133443457756442148) 60)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step271 : trigWitnessStepCheck entry270 entry271 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid271 : TrigWitnessValid 271 entry271 :=
  trigWitness_step 270 entry270 entry271 valid270 step271
end EHP.TrigTable
