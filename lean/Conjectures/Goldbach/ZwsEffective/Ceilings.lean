import Conjectures.Goldbach.ZwsAllSpectral.SpanPos
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartB01
import Conjectures.Goldbach.ZwsAllSpectral.PartB05

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- WideCenterCuts -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc147 : Space.Arc.TailBill 69 942 1194133 173759 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short147_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (942/64)) ≤ 1.194133 := by
  have h := (arc147.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short147_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (942/64)) ⌊exp (942/64)⌋₊ ≤
    0.173759 * exp (942/64) := by
  have h := (arc147.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short147_ceiling : exp (942/64) ≤ 2467584 := by
  have h := Second.Frames.exp_lt_integer (a:=942) (b:=64) (n:=2467584)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc148 : Space.Arc.TailBill 69 938 1189887 174592 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short148_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (938/64)) ≤ 1.189887 := by
  have h := (arc148.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short148_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (938/64)) ⌊exp (938/64)⌋₊ ≤
    0.174592 * exp (938/64) := by
  have h := (arc148.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short148_ceiling : exp (938/64) ≤ 2318081 := by
  have h := Second.Frames.exp_lt_integer (a:=938) (b:=64) (n:=2318081)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc149 : Space.Arc.TailBill 69 948 1200492 172518 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short149_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (948/64)) ≤ 1.200492 := by
  have h := (arc149.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short149_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (948/64)) ⌊exp (948/64)⌋₊ ≤
    0.172518 * exp (948/64) := by
  have h := (arc149.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short149_ceiling : exp (948/64) ≤ 2710111 := by
  have h := Second.Frames.exp_lt_integer (a:=948) (b:=64) (n:=2710111)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc150 : Space.Arc.TailBill 69 954 1206791 171289 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short150_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (954/64)) ≤ 1.206791 := by
  have h := (arc150.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short150_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (954/64)) ⌊exp (954/64)⌋₊ ≤
    0.171289 * exp (954/64) := by
  have h := (arc150.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short150_ceiling : exp (954/64) ≤ 2976475 := by
  have h := Second.Frames.exp_lt_integer (a:=954) (b:=64) (n:=2976475)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc151 : Space.Arc.TailBill 69 958 1210977 170476 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short151_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (958/64)) ≤ 1.210977 := by
  have h := (arc151.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short151_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (958/64)) ⌊exp (958/64)⌋₊ ≤
    0.170476 * exp (958/64) := by
  have h := (arc151.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short151_ceiling : exp (958/64) ≤ 3168441 := by
  have h := Second.Frames.exp_lt_integer (a:=958) (b:=64) (n:=3168441)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc152 : Space.Arc.TailBill 69 964 1217228 169266 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short152_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (964/64)) ≤ 1.217228 := by
  have h := (arc152.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short152_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (964/64)) ⌊exp (964/64)⌋₊ ≤
    0.169266 * exp (964/64) := by
  have h := (arc152.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short152_ceiling : exp (964/64) ≤ 3479851 := by
  have h := Second.Frames.exp_lt_integer (a:=964) (b:=64) (n:=3479851)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc153 : Space.Arc.TailBill 69 968 1221364 168465 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short153_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (968/64)) ≤ 1.221364 := by
  have h := (arc153.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short153_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (968/64)) ⌊exp (968/64)⌋₊ ≤
    0.168465 * exp (968/64) := by
  have h := (arc153.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short153_ceiling : exp (968/64) ≤ 3704282 := by
  have h := Second.Frames.exp_lt_integer (a:=968) (b:=64) (n:=3704282)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc154 : Space.Arc.TailBill 69 974 1227544 167273 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short154_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (974/64)) ≤ 1.227544 := by
  have h := (arc154.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short154_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (974/64)) ⌊exp (974/64)⌋₊ ≤
    0.167273 * exp (974/64) := by
  have h := (arc154.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short154_ceiling : exp (974/64) ≤ 4068358 := by
  have h := Second.Frames.exp_lt_integer (a:=974) (b:=64) (n:=4068358)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc155 : Space.Arc.TailBill 69 980 1233686 166093 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short155_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (980/64)) ≤ 1.233686 := by
  have h := (arc155.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short155_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (980/64)) ⌊exp (980/64)⌋₊ ≤
    0.166093 * exp (980/64) := by
  have h := (arc155.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short155_ceiling : exp (980/64) ≤ 4468217 := by
  have h := Second.Frames.exp_lt_integer (a:=980) (b:=64) (n:=4468217)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc156 : Space.Arc.TailBill 69 978 1231634 166485 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short156_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (978/64)) ≤ 1.231634 := by
  have h := (arc156.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short156_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (978/64)) ⌊exp (978/64)⌋₊ ≤
    0.166485 * exp (978/64) := by
  have h := (arc156.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short156_ceiling : exp (978/64) ≤ 4330745 := by
  have h := Second.Frames.exp_lt_integer (a:=978) (b:=64) (n:=4330745)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc157 : Space.Arc.TailBill 69 978 1231634 166485 := arc156
set_option maxRecDepth 131072 in
abbrev short157_mass := short156_mass
set_option maxRecDepth 131072 in
abbrev short157_spacing := short156_spacing
set_option maxRecDepth 131072 in
abbrev short157_ceiling := short156_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc158 : Space.Arc.TailBill 69 976 1229597 166879 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short158_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (976/64)) ≤ 1.229597 := by
  have h := (arc158.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short158_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (976/64)) ⌊exp (976/64)⌋₊ ≤
    0.166879 * exp (976/64) := by
  have h := (arc158.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short158_ceiling : exp (976/64) ≤ 4197502 := by
  have h := Second.Frames.exp_lt_integer (a:=976) (b:=64) (n:=4197502)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc159 : Space.Arc.TailBill 69 982 1235723 165702 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short159_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (69/16) (982/64)) ≤ 1.235723 := by
  have h := (arc159.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short159_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (69/16) (982/64)) ⌊exp (982/64)⌋₊ ≤
    0.165702 * exp (982/64) := by
  have h := (arc159.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short159_ceiling : exp (982/64) ≤ 4610054 := by
  have h := Second.Frames.exp_lt_integer (a:=982) (b:=64) (n:=4610054)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc160 : Space.Arc.TailBill 76 1010 1171267 159760 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short160_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1010/64)) ≤ 1.171267 := by
  have h := (arc160.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short160_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1010/64)) ⌊exp (1010/64)⌋₊ ≤
    0.159760 * exp (1010/64) := by
  have h := (arc160.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short160_ceiling : exp (1010/64) ≤ 7140191 := by
  have h := Second.Frames.exp_lt_integer (a:=1010) (b:=64) (n:=7140191)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc161 : Space.Arc.TailBill 76 1016 1177510 158742 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short161_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1016/64)) ≤ 1.177510 := by
  have h := (arc161.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short161_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1016/64)) ⌊exp (1016/64)⌋₊ ≤
    0.158742 * exp (1016/64) := by
  have h := (arc161.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short161_ceiling : exp (1016/64) ≤ 7841966 := by
  have h := Second.Frames.exp_lt_integer (a:=1016) (b:=64) (n:=7841966)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc162 : Space.Arc.TailBill 76 1026 1188005 157122 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short162_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1026/64)) ≤ 1.188005 := by
  have h := (arc162.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short162_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1026/64)) ⌊exp (1026/64)⌋₊ ≤
    0.157122 * exp (1026/64) := by
  have h := (arc162.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short162_ceiling : exp (1026/64) ≤ 9168186 := by
  have h := Second.Frames.exp_lt_integer (a:=1026) (b:=64) (n:=9168186)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc163 : Space.Arc.TailBill 76 1040 1202821 155027 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short163_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1040/64)) ≤ 1.202821 := by
  have h := (arc163.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short163_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1040/64)) ⌊exp (1040/64)⌋₊ ≤
    0.155027 * exp (1040/64) := by
  have h := (arc163.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short163_ceiling : exp (1040/64) ≤ 11409992 := by
  have h := Second.Frames.exp_lt_integer (a:=1040) (b:=64) (n:=11409992)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc164 : Space.Arc.TailBill 76 1052 1214935 153372 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short164_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1052/64)) ≤ 1.214935 := by
  have h := (arc164.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short164_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1052/64)) ⌊exp (1052/64)⌋₊ ≤
    0.153372 * exp (1052/64) := by
  have h := (arc164.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short164_ceiling : exp (1052/64) ≤ 13763078 := by
  have h := Second.Frames.exp_lt_integer (a:=1052) (b:=64) (n:=13763078)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc165 : Space.Arc.TailBill 76 1050 1213032 153652 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short165_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1050/64)) ≤ 1.213032 := by
  have h := (arc165.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short165_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1050/64)) ⌊exp (1050/64)⌋₊ ≤
    0.153652 * exp (1050/64) := by
  have h := (arc165.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short165_ceiling : exp (1050/64) ≤ 13339632 := by
  have h := Second.Frames.exp_lt_integer (a:=1050) (b:=64) (n:=13339632)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc166 : Space.Arc.TailBill 76 1060 1222515 152236 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short166_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1060/64)) ≤ 1.222515 := by
  have h := (arc166.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short166_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1060/64)) ⌊exp (1060/64)⌋₊ ≤
    0.152236 * exp (1060/64) := by
  have h := (arc166.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short166_ceiling : exp (1060/64) ≤ 15595610 := by
  have h := Second.Frames.exp_lt_integer (a:=1060) (b:=64) (n:=15595610)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc167 : Space.Arc.TailBill 76 1068 1230037 151074 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short167_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1068/64)) ≤ 1.230037 := by
  have h := (arc167.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short167_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1068/64)) ⌊exp (1068/64)⌋₊ ≤
    0.151074 * exp (1068/64) := by
  have h := (arc167.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short167_ceiling : exp (1068/64) ≤ 17672141 := by
  have h := Second.Frames.exp_lt_integer (a:=1068) (b:=64) (n:=17672141)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc168 : Space.Arc.TailBill 76 1106 1265015 145364 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short168_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (76/16) (1106/64)) ≤ 1.265015 := by
  have h := (arc168.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short168_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (76/16) (1106/64)) ⌊exp (1106/64)⌋₊ ≤
    0.145364 * exp (1106/64) := by
  have h := (arc168.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short168_ceiling : exp (1106/64) ≤ 32000114 := by
  have h := Second.Frames.exp_lt_integer (a:=1106) (b:=64) (n:=32000114)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc169 : Space.Arc.TailBill 84 1150 1225325 138514 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short169_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1150/64)) ≤ 1.225325 := by
  have h := (arc169.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short169_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1150/64)) ⌊exp (1150/64)⌋₊ ≤
    0.138514 * exp (1150/64) := by
  have h := (arc169.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short169_ceiling : exp (1150/64) ≤ 63639825 := by
  have h := Second.Frames.exp_lt_integer (a:=1150) (b:=64) (n:=63639825)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc170 : Space.Arc.TailBill 84 1164 1237431 136498 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short170_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1164/64)) ≤ 1.237431 := by
  have h := (arc170.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short170_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1164/64)) ⌊exp (1164/64)⌋₊ ≤
    0.136498 * exp (1164/64) := by
  have h := (arc170.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short170_ceiling : exp (1164/64) ≤ 79201041 := by
  have h := Second.Frames.exp_lt_integer (a:=1164) (b:=64) (n:=79201041)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc171 : Space.Arc.TailBill 84 1184 1254475 133683 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short171_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1184/64)) ≤ 1.254475 := by
  have h := (arc171.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short171_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1184/64)) ⌊exp (1184/64)⌋₊ ≤
    0.133683 * exp (1184/64) := by
  have h := (arc171.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short171_ceiling : exp (1184/64) ≤ 108254988 := by
  have h := Second.Frames.exp_lt_integer (a:=1184) (b:=64) (n:=108254988)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc172 : Space.Arc.TailBill 84 1200 1267903 131491 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short172_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1200/64)) ≤ 1.267903 := by
  have h := (arc172.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short172_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1200/64)) ⌊exp (1200/64)⌋₊ ≤
    0.131491 * exp (1200/64) := by
  have h := (arc172.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short172_ceiling : exp (1200/64) ≤ 139002156 := by
  have h := Second.Frames.exp_lt_integer (a:=1200) (b:=64) (n:=139002156)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc173 : Space.Arc.TailBill 84 1194 1262889 132307 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short173_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1194/64)) ≤ 1.262889 := by
  have h := (arc173.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short173_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1194/64)) ⌊exp (1194/64)⌋₊ ≤
    0.132307 * exp (1194/64) := by
  have h := (arc173.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short173_ceiling : exp (1194/64) ≤ 126562904 := by
  have h := Second.Frames.exp_lt_integer (a:=1194) (b:=64) (n:=126562904)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc174 : Space.Arc.TailBill 84 1214 1279507 129619 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short174_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1214/64)) ≤ 1.279507 := by
  have h := (arc174.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short174_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1214/64)) ⌊exp (1214/64)⌋₊ ≤
    0.129619 * exp (1214/64) := by
  have h := (arc174.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short174_ceiling : exp (1214/64) ≤ 172990978 := by
  have h := Second.Frames.exp_lt_integer (a:=1214) (b:=64) (n:=172990978)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc175 : Space.Arc.TailBill 84 1216 1281154 129356 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short175_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1216/64)) ≤ 1.281154 := by
  have h := (arc175.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short175_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1216/64)) ⌊exp (1216/64)⌋₊ ≤
    0.129356 * exp (1216/64) := by
  have h := (arc175.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short175_ceiling : exp (1216/64) ≤ 178482301 := by
  have h := Second.Frames.exp_lt_integer (a:=1216) (b:=64) (n:=178482301)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc176 : Space.Arc.TailBill 84 1210 1276205 130150 := by
  unfold Space.Arc.TailBill
  decide +kernel
set_option maxRecDepth 131072 in
theorem short176_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1210/64)) ≤ 1.276205 := by
  have h := (arc176.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short176_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1210/64)) ⌊exp (1210/64)⌋₊ ≤
    0.130150 * exp (1210/64) := by
  have h := (arc176.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short176_ceiling : exp (1210/64) ≤ 162509985 := by
  have h := Second.Frames.exp_lt_integer (a:=1210) (b:=64) (n:=162509985)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
end

/- WideCenterPlans -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def centerPlan69 : Plan := ⟨79,fun
  | 0 => ⟨10010765664,112480305987306,1548018972151156⟩
  | 1 => ⟨10013057246,102707565934929,1390680633086317⟩
  | 2 => ⟨10015778292,93476337744017,1244693943344573⟩
  | 3 => ⟨10019364119,83872538372379,1096784423754510⟩
  | 4 => ⟨10024093047,74087694754727,949455994197575⟩
  | 5 => ⟨10029721581,65384183328061,820694520075135⟩
  | 6 => ⟨10036360336,57691400058460,708604614218544⟩
  | 7 => ⟨10043454583,51485052773470,619630020207862⟩
  | 8 => ⟨10052091122,45709441858111,538645935144190⟩
  | 9 => ⟨10061101831,41041101033366,474332614270692⟩
  | 10 => ⟨10072580223,36339658666505,411004885139078⟩
  | 11 => ⟨10085189937,32369521432350,358551793434336⟩
  | 12 => ⟨10100053569,28703504048916,310927875522712⟩
  | 13 => ⟨10116303942,25590880365003,271055650744492⟩
  | 14 => ⟨10135659905,22750149520310,235371915136930⟩
  | 15 => ⟨10155812389,20418097103934,206522714653797⟩
  | 16 => ⟨10179787794,18246894110826,180066586381366⟩
  | 17 => ⟨10206483066,16367767033968,157637580163839⟩
  | 18 => ⟨10238852437,14579935531111,136571253646070⟩
  | 19 => ⟨10270818878,13210876047717,120705868279910⟩
  | 20 => ⟨10303585874,12128097828306,108375818649317⟩
  | 21 => ⟨10339208589,11220183709921,98238670352697⟩
  | 22 => ⟨10376353060,10418205981225,89378272900829⟩
  | 23 => ⟨10414132194,9733471227247,81963680431105⟩
  | 24 => ⟨10466615064,8950175827654,73408230845136⟩
  | 25 => ⟨10517400238,8357782030792,67125729764427⟩
  | 26 => ⟨10579532026,7811045474269,61401795464888⟩
  | 27 => ⟨10812778659,5986394985518,45523095811158⟩
  | 28 => ⟨10969165467,5054890164052,37416673883865⟩
  | 29 => ⟨11268784521,3672585306851,26044861383388⟩
  | 30 => ⟨11469415764,3010390891899,20673649372053⟩
  | 31 => ⟨11714900733,2392736722838,15754253822127⟩
  | 32 => ⟨11978102235,1889848455974,11930606712318⟩
  | 33 => ⟨12255355954,1486498145679,8944442337902⟩
  | 34 => ⟨12333286622,1412406786700,8287134039341⟩
  | 35 => ⟨12631366028,1102071046640,6143212420962⟩
  | 36 => ⟨12957387470,860713047683,4592901906062⟩
  | 37 => ⟨13423878963,616854059227,2999835871985⟩
  | 38 => ⟨14026934495,429996227473,1876970167369⟩
  | 39 => ⟨14720736127,298535005066,1172111050749⟩
  | 40 => ⟨15548094574,199175961969,680906924827⟩
  | 41 => ⟨15652164818,191544699058,624359544817⟩
  | 42 => ⟨16984263952,116300446759,282712007243⟩
  | 43 => ⟨18732644064,68681366196,104371551108⟩
  | _ + 44 => ⟨22479172877,41208819718,22528600405⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def centerPlan76 : Plan := ⟨127,fun
  | 0 => ⟨10020560543,649822681526176,10035650055800057⟩
  | 1 => ⟨10024367650,574156221548242,8730078742582412⟩
  | 2 => ⟨10028776163,506754267624416,7583006358345125⟩
  | 3 => ⟨10033772029,447507131056279,6588116122728881⟩
  | 4 => ⟨10039463128,394892678323522,5717752228673265⟩
  | 5 => ⟨10045958050,348331714618596,4959268143853977⟩
  | 6 => ⟨10053411675,306497172597787,4288120680031036⟩
  | 7 => ⟨10062290292,267838977958140,3679507571363275⟩
  | 8 => ⟨10072732940,232664165050346,3135478651320551⟩
  | 9 => ⟨10084654879,202107803023014,2671006698514495⟩
  | 10 => ⟨10098535422,174818882077547,2263754931148005⟩
  | 11 => ⟨10113602449,152363452936002,1934291436054370⟩
  | 12 => ⟨10130838087,132666586711766,1650321100572181⟩
  | 13 => ⟨10149292723,116374805786887,1419407027448589⟩
  | 14 => ⟨10170557134,101796800251524,1216428920531938⟩
  | 15 => ⟨10194036975,89370843873906,1046241197190994⟩
  | 16 => ⟨10220363937,78419320113266,898889006983654⟩
  | 17 => ⟨10249294649,69080941680107,775329481194346⟩
  | 18 => ⟨10283402750,60489840989106,663485164237369⟩
  | 19 => ⟨10319268552,53422628725449,572869866885543⟩
  | 20 => ⟨10359991341,47179075572009,494079422208423⟩
  | 21 => ⟨10402521889,42081856724948,430805398875902⟩
  | 22 => ⟨10449090270,37747704830813,377894801776246⟩
  | 23 => ⟨10498866707,34137816809642,334495180386167⟩
  | 24 => ⟨10555354301,30889307367517,295904891603678⟩
  | 25 => ⟨10613367447,28238068085975,264934227534667⟩
  | 26 => ⟨10674264705,25970833260642,238816220479943⟩
  | 27 => ⟨10744140639,23915803576128,215468376272237⟩
  | 28 => ⟨10961287947,18323682700689,160457143685395⟩
  | 29 => ⟨11134661304,14874299276540,127077237229482⟩
  | 30 => ⟨11268967242,12733150641205,105831628990373⟩
  | 31 => ⟨11475925985,10093989694515,81552015270532⟩
  | 32 => ⟨11630688039,8587131543249,67502525287500⟩
  | 33 => ⟨11887109478,6581188315934,50046157492499⟩
  | 34 => ⟨12059034491,5557131490064,41134301625822⟩
  | 35 => ⟨12388422950,4037484257084,28632614092643⟩
  | 36 => ⟨12608988414,3309495850523,22727731802565⟩
  | 37 => ⟨12878864160,2630473098006,17319557334800⟩
  | 38 => ⟨13168216709,2077619102553,13116002149383⟩
  | 39 => ⟨13473017669,1634192907696,9833139902921⟩
  | 40 => ⟨13558691334,1552740015395,9110523085134⟩
  | 41 => ⟨13886387170,1211570087344,6753586742095⟩
  | 42 => ⟨14244801292,946231357350,5049241226736⟩
  | 43 => ⟨14757642221,678143145756,3297892110058⟩
  | 44 => ⟨15420615852,472719584155,2063461259194⟩
  | 45 => ⟨16183351890,328196701352,1288569092222⟩
  | 46 => ⟨17092914616,218965590626,748560144920⟩
  | 47 => ⟨17207325021,210576104395,686394357744⟩
  | 48 => ⟨18671778215,127855770159,310801569783⟩
  | _ + 49 => ⟨20593873031,75505376078,114741649077⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def centerPlan84 : Plan := ⟨191,fun
  | 0 => ⟨10009770294,8368284090485104,157526055787984611⟩
  | 1 => ⟨10011229590,7505978394942829,139565950006656670⟩
  | 2 => ⟨10012954567,6694133750035775,122928702591547135⟩
  | 3 => ⟨10014903686,5969947264877983,108264207103631625⟩
  | 4 => ⟨10017087574,5328934047630379,95437971679244095⟩
  | 5 => ⟨10019512995,4763317277383773,84248491876570705⟩
  | 6 => ⟨10022326976,4239209953587204,74034802918971534⟩
  | 7 => ⟨10025599641,3753025555769671,64694957669231413⟩
  | 8 => ⟨10029435747,3303204345314325,56187859490830286⟩
  | 9 => ⟨10033867119,2894465173375488,48564505640396416⟩
  | 10 => ⟨10039013147,2524358470821929,41763566496033493⟩
  | 11 => ⟨10044966656,2192228389941090,35743590195424514⟩
  | 12 => ⟨10051970115,1890012050617900,30348398476597606⟩
  | 13 => ⟨10059620169,1637783834175045,25898382887353301⟩
  | 14 => ⟨10068197748,1418432582506960,22081158720028454⟩
  | 15 => ⟨10077817573,1227856356553564,18810357782166063⟩
  | 16 => ⟨10088641171,1062193323454021,16007385803073187⟩
  | 17 => ⟨10100660487,919525594311999,13626829842712879⟩
  | 18 => ⟨10114272155,794283664458725,11568264382305827⟩
  | 19 => ⟨10129334736,686821761555785,9829260315886420⟩
  | 20 => ⟨10146860221,589996485442402,8290016153952827⟩
  | 21 => ⟨10166195193,508077198103566,7008985672916806⟩
  | 22 => ⟨10188385298,435751538118151,5897301366971121⟩
  | 23 => ⟨10212372586,375691815807985,4988656863767871⟩
  | 24 => ⟨10239106148,324096912374239,4221294193595262⟩
  | 25 => ⟨10268216927,280888205922948,3588682067371804⟩
  | 26 => ⟨10301257619,242732301887263,3039112233552177⟩
  | 27 => ⟨10336330820,211660983219980,2599165927963722⟩
  | 28 => ⟨10376725298,183675063394370,2209727447529847⟩
  | 29 => ⟨10419689825,160407438069804,1890179874117362⟩
  | 30 => ⟨10468436811,139767581040356,1611512398339186⟩
  | 31 => ⟨10519959531,122789202832336,1385938500504876⟩
  | 32 => ⟨10575166436,108551562507545,1199666670688082⟩
  | 33 => ⟨10633477522,96876914733511,1049401086090353⟩
  | 34 => ⟨10700256634,86383876495781,916241626364670⟩
  | 35 => ⟨10772646179,77362085589716,803216291695973⟩
  | 36 => ⟨10851164387,69674442081089,708177123298610⟩
  | 37 => ⟨11004785524,56672472258394,563156365674187⟩
  | 38 => ⟨11146621916,47206251075545,457696387335546⟩
  | 39 => ⟨11320190847,37746286238747,357050721202190⟩
  | 40 => ⟨11510710982,29814870631095,274993054095822⟩
  | 41 => ⟨11633318492,25895059394725,233300394172160⟩
  | 42 => ⟨11868436765,19840138356801,173736468976051⟩
  | 43 => ⟨12056158385,16105286280465,137594063912604⟩
  | 44 => ⟨12201579392,13786937624170,114590183425062⟩
  | 45 => ⟨12425665901,10929361492587,88301205203822⟩
  | 46 => ⟨12593235959,9297796774210,73088988879243⟩
  | 47 => ⟨12870878664,7125843034566,54187943826384⟩
  | 48 => ⟨13057032075,6017035954550,44538548762143⟩
  | 49 => ⟨13413680501,4371623738657,31002229977141⟩
  | 50 => ⟨13652499815,3583387501201,24608663600260⟩
  | 51 => ⟨13944710296,2848169282386,18752912250989⟩
  | 52 => ⟨14258009467,2249561462109,14201473665666⟩
  | 53 => ⟨14588035549,1769437613607,10646923947684⟩
  | 54 => ⟨15035615232,1311838812891,7312509038523⟩
  | 55 => ⟨15423691466,1024540828066,5467113034627⟩
  | 56 => ⟨15978974765,734265816391,3570823442980⟩
  | 57 => ⟨16696815648,511841538997,2234231925155⟩
  | 58 => ⟨17522675208,355358039616,1395210203624⟩
  | 59 => ⟨18507512733,237087035633,810510479045⟩
  | 60 => ⟨18631391667,228003241165,743199893134⟩
  | _ + 61 => ⟨20217042021,138437027703,336523298659⟩⟩
end ChenLoghat.Wide.Allowance
end
end

/- WideCenterRows -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SignedReflection.Targets
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_147a (c : Cell) (g : GRH) (hy : c.Y=1030/64) (hh : c.h=34/64)
    (hv : c.hi≤26.494250) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26911 0.83268 := by
  have hs : Shell.M 249 424 ≤ 531167032 := by decide +kernel
  refine c.wide_grid g (L:=0.53206356) (M:=0.50553295) (R:=0.50446246) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_148a (c : Cell) (g : GRH) (hy : c.Y=1036/64) (hh : c.h=34/64)
    (hv : c.hi≤26.525500) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26694 0.82897 := by
  have hs : Shell.M 250 425 ≤ 529834593 := by decide +kernel
  refine c.wide_grid g (L:=0.52723634) (M:=0.50081313) (R:=0.50131884) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_149a (c : Cell) (g : GRH) (hy : c.Y=1039/64) (hh : c.h=34/64)
    (hv : c.hi≤26.728625) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26884 0.83357 := by
  have hs : Shell.M 251 428 ≤ 533720860 := by decide +kernel
  refine c.wide_grid g (L:=0.53187536) (M:=0.50557563) (R:=0.49976166) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_150a (c : Cell) (g : GRH) (hy : c.Y=1044/64) (hh : c.h=34/64)
    (hv : c.hi≤26.900500) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26942 0.83635 := by
  have hs : Shell.M 252 431 ≤ 537646108 := by decide +kernel
  refine c.wide_grid g (L:=0.53332235) (M:=0.50716448) (R:=0.49718771) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_151a (c : Cell) (g : GRH) (hy : c.Y=1050/64) (hh : c.h=34/64)
    (hv : c.hi≤27.056750) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26924 0.83363 := by
  have hs : Shell.M 254 433 ≤ 532707738 := by decide +kernel
  refine c.wide_grid g (L:=0.53319097) (M:=0.50718317) (R:=0.4941337) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_152a (c : Cell) (g : GRH) (hy : c.Y=1055/64) (hh : c.h=34/64)
    (hv : c.hi≤27.228625) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26982 0.83597 := by
  have hs : Shell.M 255 436 ≤ 535770237 := by decide +kernel
  refine c.wide_grid g (L:=0.53461408) (M:=0.50874498) (R:=0.49161716) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_153a (c : Cell) (g : GRH) (hy : c.Y=1061/64) (hh : c.h=34/64)
    (hv : c.hi≤27.384875) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26965 0.8373 := by
  have hs : Shell.M 256 439 ≤ 538908167 := by decide +kernel
  refine c.wide_grid g (L:=0.53447673) (M:=0.50875442) (R:=0.4886309) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_154a (c : Cell) (g : GRH) (hy : c.Y=1066/64) (hh : c.h=34/64)
    (hv : c.hi≤27.556750) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27022 0.83713 := by
  have hs : Shell.M 258 441 ≤ 536969295 := by decide +kernel
  refine c.wide_grid g (L:=0.53587666) (M:=0.51029) (R:=0.48616988) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_155a (c : Cell) (g : GRH) (hy : c.Y=1069/64) (hh : c.h=32/64)
    (hv : c.hi≤27.697375) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27125 0.83996 := by
  have hs : Shell.M 259 444 ≤ 539742880 := by decide +kernel
  refine c.wide_grid g (L:=0.53613352) (M:=0.51214014) (R:=0.51277655) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_156a (c : Cell) (g : GRH) (hy : c.Y=1078/64) (hh : c.h=32/64)
    (hv : c.hi≤27.806750) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26884 0.83401 := by
  have hs : Shell.M 261 445 ≤ 534599843 := by decide +kernel
  refine c.wide_grid g (L:=0.53143324) (M:=0.50760032) (R:=0.50820206) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_157a (c : Cell) (g : GRH) (hy : c.Y=1086/64) (hh : c.h=32/64)
    (hv : c.hi≤27.931750) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26693 0.82928 := by
  have hs : Shell.M 263 447 ≤ 530480340 := by decide +kernel
  refine c.wide_grid g (L:=0.52829939) (M:=0.50461604) (R:=0.50420374) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_158a (c : Cell) (g : GRH) (hy : c.Y=1095/64) (hh : c.h=32/64)
    (hv : c.hi≤28.041125) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26459 0.82434 := by
  have hs : Shell.M 265 449 ≤ 527148373 := by decide +kernel
  refine c.wide_grid g (L:=0.52370489) (M:=0.50017755) (R:=0.49978009) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_159a (c : Cell) (g : GRH) (hy : c.Y=1100/64) (hh : c.h=32/64)
    (hv : c.hi≤28.213000) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26518 0.82519 := by
  have hs : Shell.M 267 452 ≤ 527208605 := by decide +kernel
  refine c.wide_grid g (L:=0.52512293) (M:=0.50171632) (R:=0.49735584) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
end SpectralChen.Intervals.Rows.Ordered.Cell
end
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SignedReflection.Targets
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_160a (c : Cell) (g : GRH) (hy : c.Y=1094/64) (hh : c.h=32/64)
    (hv : c.hi≤28.119250) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26638 0.82796 := by
  have hs : Shell.M 265 450 ≤ 529380620 := by decide +kernel
  refine c.wide_grid g (L:=0.52742828) (M:=0.50391235) (R:=0.50026777) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_161a (c : Cell) (g : GRH) (hy : c.Y=1099/64) (hh : c.h=32/64)
    (hv : c.hi≤28.291125) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26696 0.83049 := by
  have hs : Shell.M 266 453 ≤ 532814258 := by decide +kernel
  refine c.wide_grid g (L:=0.52882499) (M:=0.50542961) (R:=0.49783881) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_162a (c : Cell) (g : GRH) (hy : c.Y=1110/64) (hh : c.h=32/64)
    (hv : c.hi≤28.619250) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26739 0.83121 := by
  have hs : Shell.M 269 458 ≤ 533042746 := by decide +kernel
  refine c.wide_grid g (L:=0.53009991) (M:=0.50695012) (R:=0.49257713) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_163a (c : Cell) (g : GRH) (hy : c.Y=1119/64) (hh : c.h=32/64)
    (hv : c.hi≤28.978625) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26923 0.83663 := by
  have hs : Shell.M 271 464 ≤ 538729501 := by decide +kernel
  refine c.wide_grid g (L:=0.53426469) (M:=0.51133917) (R:=0.48835405) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_164a (c : Cell) (g : GRH) (hy : c.Y=1127/64) (hh : c.h=30/64)
    (hv : c.hi≤29.291125) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27066 0.83859 := by
  have hs : Shell.M 274 469 ≤ 538664623 := by decide +kernel
  refine c.wide_grid g (L:=0.5358332) (M:=0.51452196) (R:=0.51486093) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_165a (c : Cell) (g : GRH) (hy : c.Y=1144/64) (hh : c.h=30/64)
    (hv : c.hi≤29.525500) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.2667 0.82979 := by
  have hs : Shell.M 278 473 ≤ 532143778 := by decide +kernel
  refine c.wide_grid g (L:=0.52842496) (M:=0.50737502) (R:=0.50674824) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_166a (c : Cell) (g : GRH) (hy : c.Y=1155/64) (hh : c.h=30/64)
    (hv : c.hi≤29.853625) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26713 0.8306 := by
  have hs : Shell.M 281 478 ≤ 532561922 := by decide +kernel
  refine c.wide_grid g (L:=0.52965105) (M:=0.50881324) (R:=0.50163359) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_167a (c : Cell) (g : GRH) (hy : c.Y=1183/64) (hh : c.h=30/64)
    (hv : c.hi≤30.416125) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26392 0.82328 := by
  have hs : Shell.M 288 487 ≤ 526916463 := by decide +kernel
  refine c.wide_grid g (L:=0.52373346) (M:=0.50334822) (R:=0.48906826) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_168a (c : Cell) (g : GRH) (hy : c.Y=1194/64) (hh : c.h=28/64)
    (hv : c.hi≤31.181750) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27094 0.84008 := by
  have hs : Shell.M 291 499 ≤ 540852074 := by decide +kernel
  refine c.wide_grid g (L:=0.53738171) (M:=0.5186411) (R:=0.51690153) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
end SpectralChen.Intervals.Rows.Ordered.Cell
end
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SignedReflection.Targets
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_169a (c : Cell) (g : GRH) (hy : c.Y=1204/64) (hh : c.h=28/64)
    (hv : c.hi≤31.525500) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27199 0.84234 := by
  have hs : Shell.M 294 505 ≤ 542438283 := by decide +kernel
  refine c.wide_grid g (L:=0.5398057) (M:=0.52123897) (R:=0.51237911) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_170a (c : Cell) (g : GRH) (hy : c.Y=1229/64) (hh : c.h=28/64)
    (hv : c.hi≤32.134875) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27079 0.84079 := by
  have hs : Shell.M 300 515 ≤ 542690087 := by decide +kernel
  refine c.wide_grid g (L:=0.53791516) (M:=0.51971654) (R:=0.50141159) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_171a (c : Cell) (g : GRH) (hy : c.Y=1251/64) (hh : c.h=28/64)
    (hv : c.hi≤32.791125) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27155 0.84297 := by
  have hs : Shell.M 305 525 ≤ 544930144 := by decide +kernel
  refine c.wide_grid g (L:=0.53997885) (M:=0.5221168) (R:=0.4921411) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_172a (c : Cell) (g : GRH) (hy : c.Y=1273/64) (hh : c.h=26/64)
    (hv : c.hi≤33.384875) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.27119 0.84229 := by
  have hs : Shell.M 311 535 ≤ 544564539 := by decide +kernel
  refine c.wide_grid g (L:=0.5384901) (M:=0.52219367) (R:=0.51850623) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_173a (c : Cell) (g : GRH) (hy : c.Y=1308/64) (hh : c.h=26/64)
    (hv : c.hi≤33.838000) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26398 0.82453 := by
  have hs : Shell.M 320 542 ≤ 529236647 := by decide +kernel
  refine c.wide_grid g (L:=0.52429088) (M:=0.50834918) (R:=0.5040007) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_174a (c : Cell) (g : GRH) (hy : c.Y=1330/64) (hh : c.h=26/64)
    (hv : c.hi≤34.494250) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26485 0.82562 := by
  have hs : Shell.M 326 552 ≤ 528980464 := by decide +kernel
  refine c.wide_grid g (L:=0.52648399) (M:=0.5108209) (R:=0.49529093) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_175a (c : Cell) (g : GRH) (hy : c.Y=1361/64) (hh : c.h=26/64)
    (hv : c.hi≤35.009875) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.26039 0.81688 := by
  have hs : Shell.M 333 561 ≤ 523995412 := by decide +kernel
  refine c.wide_grid g (L:=0.51782668) (M:=0.50247295) (R:=0.48351661) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wide_T5_176a (c : Cell) (g : GRH) (hy : c.Y=1396/64) (hh : c.h=26/64)
    (hv : c.hi≤35.463000) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.2538 0.8005 := by
  have hs : Shell.M 342 568 ≤ 509686599 := by decide +kernel
  refine c.wide_grid g (L:=0.50480697) (M:=0.48976685) (R:=0.47087793) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
end SpectralChen.Intervals.Rows.Ordered.Cell
end
end
