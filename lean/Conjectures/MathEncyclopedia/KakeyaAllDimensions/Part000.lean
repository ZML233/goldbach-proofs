import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

section RootAliasesSetup
open scoped Pointwise
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_add_apply {F : Type*} {α : outParam (Type*)} {β : outParam (Type*)} [FunLike F α β]
    [Add β] [Add F] [IsAddApply F] (f g : F) (x : α) : (f + g) x = f x + g x := add_apply f g x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_smul_apply {M F : Type*} {α : outParam (Type*)} {β : outParam (Type*)} [FunLike F α β]
    [SMul M β] [SMul M F] [IsSMulApply M F] (f : F) (n : M) (x : α) : (n • f) x = n • f x :=
  smul_apply f n x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_zero_apply {F : Type*} {α : outParam (Type*)} {β : outParam (Type*)} [FunLike F α β]
    [Zero β] [Zero F] [IsZeroApply F] (x : α) : (0 : F) x = 0 :=
  zero_apply x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_sub_apply {F : Type*} {α : outParam (Type*)} {β : outParam (Type*)} [FunLike F α β]
    [Sub β] [Sub F] [IsSubApply F] (f g : F) (x : α) : (f - g) x = f x - g x :=
  sub_apply f g x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_sum_apply {F α β ι : Type*} [FunLike F α β]
    [AddCommMonoid β] [AddCommMonoid F] [IsZeroApply F] [IsAddApply F] (s : Finset ι) (f : ι → F)
    (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x :=
  sum_apply s f x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_norm_sub_le {E : Type*} [SeminormedAddGroup E] (a b : E) : ‖a - b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_sub_le a b
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_dist_eq_norm {E : Type*} [SeminormedAddCommGroup E] (a b : E) : dist a b = ‖a - b‖ :=
  dist_eq_norm a b
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable abbrev r_fderiv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (f : E → F) (x : E) : E →L[𝕜] F :=
  fderiv 𝕜 f x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem r_smul_ball {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (x : E) (r : ℝ) :
    c • Metric.ball x r = Metric.ball (c • x) (‖c‖ * r) :=
  smul_ball hc x r
end RootAliasesSetup
