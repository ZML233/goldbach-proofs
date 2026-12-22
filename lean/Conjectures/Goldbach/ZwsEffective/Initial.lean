import Conjectures.Goldbach.ZwsEffective.Semantics
import Conjectures.Goldbach.ZwsEffective.Slabs00_00
import Conjectures.Goldbach.ZwsEffective.Slabs01_00
import Conjectures.Goldbach.ZwsEffective.Slabs02_00
import Conjectures.Goldbach.ZwsEffective.Slabs03_00
import Conjectures.Goldbach.ZwsEffective.Slabs04_00
import Conjectures.Goldbach.ZwsEffective.Slabs05_00
import Conjectures.Goldbach.ZwsEffective.Slabs06_00
import Conjectures.Goldbach.ZwsEffective.Slabs06_01
import Conjectures.Goldbach.ZwsEffective.Slabs07_00
import Conjectures.Goldbach.ZwsEffective.Slabs07_01
import Conjectures.Goldbach.ZwsEffective.Slabs08_00
import Conjectures.Goldbach.ZwsEffective.Slabs08_01
import Conjectures.Goldbach.ZwsEffective.Slabs09_00
import Conjectures.Goldbach.ZwsEffective.Slabs09_01
import Conjectures.Goldbach.ZwsEffective.Slabs10_00
import Conjectures.Goldbach.ZwsEffective.Slabs10_01
import Conjectures.Goldbach.ZwsEffective.Slabs10_02
import Conjectures.Goldbach.ZwsEffective.Slabs10_03
import Conjectures.Goldbach.ZwsEffective.Slabs10_04
import Conjectures.Goldbach.ZwsEffective.Slabs11_00
import Conjectures.Goldbach.ZwsEffective.Slabs11_01
import Conjectures.Goldbach.ZwsEffective.Slabs11_02
import Conjectures.Goldbach.ZwsEffective.Slabs11_03
import Conjectures.Goldbach.ZwsEffective.Slabs11_04
import Conjectures.Goldbach.ZwsEffective.Slabs11_05
import Conjectures.Goldbach.ZwsEffective.Slabs11_06
import Conjectures.Goldbach.ZwsEffective.Slabs11_07
import Conjectures.Goldbach.ZwsEffective.Slabs11_08
import Conjectures.Goldbach.ZwsEffective.Slabs11_09

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- FortQuantSegment09 -/
section
namespace ChenQuant
theorem primes00 : OnlyPrime 187501 16384 firstMask00 :=
  (page_sound first00_00)
theorem primes01 : OnlyPrime 330001 32768 firstMask01 :=
  (page_sound first01_00)
theorem primes02 : OnlyPrime 600001 32768 firstMask02 :=
  (page_sound first02_00)
theorem primes03 : OnlyPrime 1075001 65536 firstMask03 :=
  (page_sound first03_00)
theorem primes04 : OnlyPrime 1975001 131072 firstMask04 :=
  (page_sound first04_00)
theorem primes05 : OnlyPrime 3625001 131072 firstMask05 :=
  (page_sound first05_00)
theorem primes06 : OnlyPrime 6750001 262144 firstMask06 :=
  (page_sound first06_00)
theorem primes07 : OnlyPrime 12500001 524288 firstMask07 :=
  (merge_prime (page_sound first07_00) (page_sound first07_01))
theorem primes08 : OnlyPrime 23500001 1048576 firstMask08 :=
  (merge_prime (merge_prime (page_sound first08_00) (page_sound first08_01)) (merge_prime (page_sound first08_02) (page_sound first08_03)))
theorem primes09 : OnlyPrime 44625001 2097152 firstMask09 :=
  (merge_prime (merge_prime (merge_prime (page_sound first09_00) (page_sound first09_01)) (merge_prime (page_sound first09_02) (page_sound first09_03))) (merge_prime (merge_prime (page_sound first09_04) (page_sound first09_05)) (merge_prime (page_sound first09_06) (page_sound first09_07))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem segment09 : Range 605001 178500000 :=
  (join (join (join (from_tests (e:=20) primes00 slab00_000 (by decide)) (from_tests (e:=20) primes01 slab01_000 (by decide))) (join (join (from_tests (e:=21) primes02 slab02_000 (by decide)) (from_tests (e:=22) primes02 slab02_001 (by decide))) (join (join (from_tests (e:=22) primes03 slab03_000 (by decide)) (from_tests (e:=22) primes03 slab03_001 (by decide))) (join (join (from_tests (e:=23) primes04 slab04_000 (by decide)) (from_tests (e:=23) primes04 slab04_001 (by decide))) (join (from_tests (e:=23) primes04 slab04_002 (by decide)) (from_tests (e:=23) primes04 slab04_003 (by decide))))))) (join (join (join (join (join (from_tests (e:=23) primes05 slab05_000 (by decide)) (from_tests (e:=24) primes05 slab05_001 (by decide))) (join (from_tests (e:=24) primes05 slab05_002 (by decide)) (from_tests (e:=24) primes05 slab05_003 (by decide)))) (join (join (from_tests (e:=24) primes05 slab05_004 (by decide)) (from_tests (e:=24) primes05 slab05_005 (by decide))) (join (from_tests (e:=24) primes05 slab05_006 (by decide)) (from_tests (e:=24) primes05 slab05_007 (by decide))))) (join (join (join (join (from_tests (e:=24) primes06 slab06_000 (by decide)) (from_tests (e:=24) primes06 slab06_001 (by decide))) (join (from_tests (e:=24) primes06 slab06_002 (by decide)) (from_tests (e:=25) primes06 slab06_003 (by decide)))) (join (join (from_tests (e:=25) primes06 slab06_004 (by decide)) (from_tests (e:=25) primes06 slab06_005 (by decide))) (join (from_tests (e:=25) primes06 slab06_006 (by decide)) (from_tests (e:=25) primes06 slab06_007 (by decide))))) (join (join (join (from_tests (e:=25) primes06 slab06_008 (by decide)) (from_tests (e:=25) primes06 slab06_009 (by decide))) (join (from_tests (e:=25) primes06 slab06_010 (by decide)) (from_tests (e:=25) primes06 slab06_011 (by decide)))) (join (join (from_tests (e:=25) primes06 slab06_012 (by decide)) (from_tests (e:=25) primes06 slab06_013 (by decide))) (join (from_tests (e:=25) primes06 slab06_014 (by decide)) (from_tests (e:=25) primes06 slab06_015 (by decide))))))) (join (join (join (join (from_tests (e:=25) primes07 slab07_000 (by decide)) (join (from_tests (e:=25) primes07 slab07_001 (by decide)) (from_tests (e:=25) primes07 slab07_002 (by decide)))) (join (join (from_tests (e:=25) primes07 slab07_003 (by decide)) (from_tests (e:=25) primes07 slab07_004 (by decide))) (join (from_tests (e:=26) primes07 slab07_005 (by decide)) (from_tests (e:=26) primes07 slab07_006 (by decide))))) (join (join (join (from_tests (e:=26) primes07 slab07_007 (by decide)) (from_tests (e:=26) primes07 slab07_008 (by decide))) (join (from_tests (e:=26) primes07 slab07_009 (by decide)) (from_tests (e:=26) primes07 slab07_010 (by decide)))) (join (join (from_tests (e:=26) primes07 slab07_011 (by decide)) (from_tests (e:=26) primes07 slab07_012 (by decide))) (join (from_tests (e:=26) primes07 slab07_013 (by decide)) (from_tests (e:=26) primes07 slab07_014 (by decide)))))) (join (join (join (join (from_tests (e:=26) primes08 slab08_000 (by decide)) (join (from_tests (e:=26) primes08 slab08_001 (by decide)) (from_tests (e:=26) primes08 slab08_002 (by decide)))) (join (join (from_tests (e:=26) primes08 slab08_003 (by decide)) (from_tests (e:=26) primes08 slab08_004 (by decide))) (join (from_tests (e:=26) primes08 slab08_005 (by decide)) (from_tests (e:=27) primes08 slab08_006 (by decide))))) (join (join (from_tests (e:=27) primes08 slab08_007 (by decide)) (join (from_tests (e:=27) primes08 slab08_008 (by decide)) (from_tests (e:=27) primes08 slab08_009 (by decide)))) (join (join (from_tests (e:=27) primes08 slab08_010 (by decide)) (from_tests (e:=27) primes08 slab08_011 (by decide))) (join (from_tests (e:=27) primes08 slab08_012 (by decide)) (from_tests (e:=27) primes08 slab08_013 (by decide)))))) (join (join (join (from_tests (e:=27) primes09 slab09_000 (by decide)) (join (from_tests (e:=27) primes09 slab09_001 (by decide)) (from_tests (e:=27) primes09 slab09_002 (by decide)))) (join (join (from_tests (e:=27) primes09 slab09_003 (by decide)) (from_tests (e:=27) primes09 slab09_004 (by decide))) (join (from_tests (e:=27) primes09 slab09_005 (by decide)) (from_tests (e:=27) primes09 slab09_006 (by decide))))) (join (join (from_tests (e:=28) primes09 slab09_007 (by decide)) (join (from_tests (e:=28) primes09 slab09_008 (by decide)) (from_tests (e:=28) primes09 slab09_009 (by decide)))) (join (join (from_tests (e:=28) primes09 slab09_010 (by decide)) (from_tests (e:=28) primes09 slab09_011 (by decide))) (join (from_tests (e:=28) primes09 slab09_012 (by decide)) (from_tests (e:=28) primes09 slab09_013 (by decide))))))))))
end ChenQuant
end

/- FortQuantSegment10 -/
section
namespace ChenQuant
theorem primes10 : OnlyPrime 85000001 4194304 firstMask10 :=
  (merge_prime (merge_prime (merge_prime (merge_prime (page_sound first10_00) (page_sound first10_01)) (merge_prime (page_sound first10_02) (page_sound first10_03))) (merge_prime (merge_prime (page_sound first10_04) (page_sound first10_05)) (merge_prime (page_sound first10_06) (page_sound first10_07)))) (merge_prime (merge_prime (merge_prime (page_sound first10_08) (page_sound first10_09)) (merge_prime (page_sound first10_10) (page_sound first10_11))) (merge_prime (merge_prime (page_sound first10_12) (page_sound first10_13)) (merge_prime (page_sound first10_14) (page_sound first10_15)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem segment10 : Range 178500000 340000000 :=
  (join (join (join (join (join (from_tests (e:=28) primes10 slab10_000 (by decide)) (from_tests (e:=28) primes10 slab10_001 (by decide))) (join (from_tests (e:=28) primes10 slab10_002 (by decide)) (from_tests (e:=28) primes10 slab10_003 (by decide)))) (join (join (from_tests (e:=28) primes10 slab10_004 (by decide)) (from_tests (e:=28) primes10 slab10_005 (by decide))) (join (from_tests (e:=28) primes10 slab10_006 (by decide)) (join (from_tests (e:=28) primes10 slab10_007 (by decide)) (from_tests (e:=28) primes10 slab10_008 (by decide)))))) (join (join (join (from_tests (e:=28) primes10 slab10_009 (by decide)) (from_tests (e:=28) primes10 slab10_010 (by decide))) (join (from_tests (e:=28) primes10 slab10_011 (by decide)) (join (from_tests (e:=28) primes10 slab10_012 (by decide)) (from_tests (e:=28) primes10 slab10_013 (by decide))))) (join (join (from_tests (e:=28) primes10 slab10_014 (by decide)) (from_tests (e:=28) primes10 slab10_015 (by decide))) (join (from_tests (e:=28) primes10 slab10_016 (by decide)) (join (from_tests (e:=28) primes10 slab10_017 (by decide)) (from_tests (e:=28) primes10 slab10_018 (by decide))))))) (join (join (join (join (from_tests (e:=28) primes10 slab10_019 (by decide)) (from_tests (e:=28) primes10 slab10_020 (by decide))) (join (from_tests (e:=28) primes10 slab10_021 (by decide)) (join (from_tests (e:=29) primes10 slab10_022 (by decide)) (from_tests (e:=29) primes10 slab10_023 (by decide))))) (join (join (from_tests (e:=29) primes10 slab10_024 (by decide)) (from_tests (e:=29) primes10 slab10_025 (by decide))) (join (from_tests (e:=29) primes10 slab10_026 (by decide)) (join (from_tests (e:=29) primes10 slab10_027 (by decide)) (from_tests (e:=29) primes10 slab10_028 (by decide)))))) (join (join (join (from_tests (e:=29) primes10 slab10_029 (by decide)) (from_tests (e:=29) primes10 slab10_030 (by decide))) (join (from_tests (e:=29) primes10 slab10_031 (by decide)) (join (from_tests (e:=29) primes10 slab10_032 (by decide)) (from_tests (e:=29) primes10 slab10_033 (by decide))))) (join (join (from_tests (e:=29) primes10 slab10_034 (by decide)) (from_tests (e:=29) primes10 slab10_035 (by decide))) (join (from_tests (e:=29) primes10 slab10_036 (by decide)) (join (from_tests (e:=29) primes10 slab10_037 (by decide)) (from_tests (e:=29) primes10 slab10_038 (by decide))))))))
end ChenQuant
end

/- FortQuantSegment11 -/
section
namespace ChenQuant
theorem primes11 : OnlyPrime 164875001 4194304 firstMask11 :=
  (merge_prime (merge_prime (merge_prime (merge_prime (page_sound first11_00) (page_sound first11_01)) (merge_prime (page_sound first11_02) (page_sound first11_03))) (merge_prime (merge_prime (page_sound first11_04) (page_sound first11_05)) (merge_prime (page_sound first11_06) (page_sound first11_07)))) (merge_prime (merge_prime (merge_prime (page_sound first11_08) (page_sound first11_09)) (merge_prime (page_sound first11_10) (page_sound first11_11))) (merge_prime (merge_prime (page_sound first11_12) (page_sound first11_13)) (merge_prime (page_sound first11_14) (page_sound first11_15)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem segment11 : Range 340000000 659500001 :=
  (join (join (join (join (join (join (from_tests (e:=29) primes11 slab11_000 (by decide)) (from_tests (e:=29) primes11 slab11_001 (by decide))) (join (from_tests (e:=29) primes11 slab11_002 (by decide)) (from_tests (e:=29) primes11 slab11_003 (by decide)))) (join (join (from_tests (e:=29) primes11 slab11_004 (by decide)) (from_tests (e:=29) primes11 slab11_005 (by decide))) (join (from_tests (e:=29) primes11 slab11_006 (by decide)) (join (from_tests (e:=29) primes11 slab11_007 (by decide)) (from_tests (e:=29) primes11 slab11_008 (by decide)))))) (join (join (join (from_tests (e:=29) primes11 slab11_009 (by decide)) (from_tests (e:=29) primes11 slab11_010 (by decide))) (join (from_tests (e:=29) primes11 slab11_011 (by decide)) (join (from_tests (e:=29) primes11 slab11_012 (by decide)) (from_tests (e:=29) primes11 slab11_013 (by decide))))) (join (join (from_tests (e:=29) primes11 slab11_014 (by decide)) (from_tests (e:=29) primes11 slab11_015 (by decide))) (join (from_tests (e:=29) primes11 slab11_016 (by decide)) (join (from_tests (e:=29) primes11 slab11_017 (by decide)) (from_tests (e:=29) primes11 slab11_018 (by decide))))))) (join (join (join (join (from_tests (e:=29) primes11 slab11_019 (by decide)) (from_tests (e:=29) primes11 slab11_020 (by decide))) (join (from_tests (e:=29) primes11 slab11_021 (by decide)) (from_tests (e:=29) primes11 slab11_022 (by decide)))) (join (join (from_tests (e:=29) primes11 slab11_023 (by decide)) (from_tests (e:=29) primes11 slab11_024 (by decide))) (join (from_tests (e:=29) primes11 slab11_025 (by decide)) (join (from_tests (e:=29) primes11 slab11_026 (by decide)) (from_tests (e:=29) primes11 slab11_027 (by decide)))))) (join (join (join (from_tests (e:=29) primes11 slab11_028 (by decide)) (from_tests (e:=29) primes11 slab11_029 (by decide))) (join (from_tests (e:=29) primes11 slab11_030 (by decide)) (join (from_tests (e:=29) primes11 slab11_031 (by decide)) (from_tests (e:=29) primes11 slab11_032 (by decide))))) (join (join (from_tests (e:=29) primes11 slab11_033 (by decide)) (from_tests (e:=29) primes11 slab11_034 (by decide))) (join (from_tests (e:=29) primes11 slab11_035 (by decide)) (join (from_tests (e:=29) primes11 slab11_036 (by decide)) (from_tests (e:=29) primes11 slab11_037 (by decide)))))))) (join (join (join (join (join (from_tests (e:=29) primes11 slab11_038 (by decide)) (from_tests (e:=29) primes11 slab11_039 (by decide))) (join (from_tests (e:=29) primes11 slab11_040 (by decide)) (from_tests (e:=29) primes11 slab11_041 (by decide)))) (join (join (from_tests (e:=29) primes11 slab11_042 (by decide)) (from_tests (e:=29) primes11 slab11_043 (by decide))) (join (from_tests (e:=29) primes11 slab11_044 (by decide)) (join (from_tests (e:=29) primes11 slab11_045 (by decide)) (from_tests (e:=29) primes11 slab11_046 (by decide)))))) (join (join (join (from_tests (e:=30) primes11 slab11_047 (by decide)) (from_tests (e:=30) primes11 slab11_048 (by decide))) (join (from_tests (e:=30) primes11 slab11_049 (by decide)) (join (from_tests (e:=30) primes11 slab11_050 (by decide)) (from_tests (e:=30) primes11 slab11_051 (by decide))))) (join (join (from_tests (e:=30) primes11 slab11_052 (by decide)) (from_tests (e:=30) primes11 slab11_053 (by decide))) (join (from_tests (e:=30) primes11 slab11_054 (by decide)) (join (from_tests (e:=30) primes11 slab11_055 (by decide)) (from_tests (e:=30) primes11 slab11_056 (by decide))))))) (join (join (join (join (from_tests (e:=30) primes11 slab11_057 (by decide)) (from_tests (e:=30) primes11 slab11_058 (by decide))) (join (from_tests (e:=30) primes11 slab11_059 (by decide)) (join (from_tests (e:=30) primes11 slab11_060 (by decide)) (from_tests (e:=30) primes11 slab11_061 (by decide))))) (join (join (from_tests (e:=30) primes11 slab11_062 (by decide)) (from_tests (e:=30) primes11 slab11_063 (by decide))) (join (from_tests (e:=30) primes11 slab11_064 (by decide)) (join (from_tests (e:=30) primes11 slab11_065 (by decide)) (from_tests (e:=30) primes11 slab11_066 (by decide)))))) (join (join (join (from_tests (e:=30) primes11 slab11_067 (by decide)) (from_tests (e:=30) primes11 slab11_068 (by decide))) (join (from_tests (e:=30) primes11 slab11_069 (by decide)) (join (from_tests (e:=30) primes11 slab11_070 (by decide)) (from_tests (e:=30) primes11 slab11_071 (by decide))))) (join (join (from_tests (e:=30) primes11 slab11_072 (by decide)) (from_tests (e:=30) primes11 slab11_073 (by decide))) (join (from_tests (e:=30) primes11 slab11_074 (by decide)) (join (from_tests (e:=30) primes11 slab11_075 (by decide)) (from_tests (e:=30) primes11 slab11_076 (by decide)))))))))
end ChenQuant
end

/- FortQuantCovered -/
section
namespace ChenQuant
theorem full : Range 605001 659500001 :=
  join segment09 (join segment10 segment11)
end ChenQuant
end

/- FortQuantMain -/
section
namespace ChenQuant
open ChenMiddle
theorem finite_effective {N : ℕ} (hl : 100000 < N)
    (hu : N ≤ 1319000000) (he : Even N) :
    (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) :=
  extend_count full hl hu he
theorem effective_of_log {N : ℕ} (hl : 100000 < N)
    (hu : Real.log N ≤ 21) (he : Even N) :
    (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) :=
  finite_effective hl ((even_of_log (by omega) hu he).trans (by decide)) he
theorem finite_count {N : ℕ} (hl : 8 ≤ N)
    (hu : N ≤ 1319000000) (he : Even N) : 0 < count N :=
  extend_pos full hl hu he
theorem finite_spectral {N : ℕ} [NeZero N] (hl : 8 ≤ N)
    (hu : N ≤ 1319000000) (he : Even N) : 0 < spectral N :=
  (spectral_pos_iff N).mpr (finite_count hl hu he)
theorem effective_iff_high : CheckMid.FrozenEffective ↔ High 1319000002 :=
  extend_high full
theorem effective_iff_above :
    CheckMid.FrozenEffective ↔ ∀ N : ℕ, Even N → 21 < Real.log N →
      (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) :=
  extend_above full
theorem positive_iff_above :
    CheckMid.FrozenPositive ↔ ∀ N : ℕ, Even N → 21 < Real.log N → 0 < count N :=
  extend_positive full
theorem all_iff_above :
    CheckMid.FrozenAllSpectral ↔ ∀ N : ℕ, Even N → 21 < Real.log N → 0 < count N :=
  CheckMid.iff_exact.trans positive_iff_above
end ChenQuant
end
