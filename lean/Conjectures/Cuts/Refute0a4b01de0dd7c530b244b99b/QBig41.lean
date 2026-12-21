import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests

/-
SPDX-License-Identifier: Apache-2.0
Long cubic progressions, part 42.
-/
namespace Neighbours.Check

lemma big430_1 : RangeOK 256 12288 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big430_2 : RangeOK 256 24576 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big430_3 : RangeOK 256 36864 6912 :=
  wide_ok (n:=54) (by decide +kernel)

lemma big431_0 : RangeOK 160000 0 2816 :=
  wide_ok (n:=22) (by decide +kernel)

lemma big432_0 : RangeOK 614656 0 1536 :=
  wide_ok (n:=12) (by decide +kernel)

lemma big433_0 : RangeOK 6912 0 6144 :=
  wide_ok (n:=48) (by decide +kernel)

lemma big433_1 : RangeOK 6912 6144 6144 :=
  wide_ok (n:=48) (by decide +kernel)

lemma big433_2 : RangeOK 6912 12288 2304 :=
  wide_ok (n:=18) (by decide +kernel)

lemma big434_0 : RangeOK 20736 0 4736 :=
  wide_ok (n:=37) (by decide +kernel)

lemma big435_0 : RangeOK 62208 0 1664 :=
  wide_ok (n:=13) (by decide +kernel)

lemma big436_0 : RangeOK 320000 0 1792 :=
  wide_ok (n:=14) (by decide +kernel)

lemma big437_0 : RangeOK 41472 0 2944 :=
  wide_ok (n:=23) (by decide +kernel)

lemma big438_0 : RangeOK 1024 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big438_1 : RangeOK 1024 12288 10880 :=
  wide_ok (n:=85) (by decide +kernel)

lemma big439_0 : RangeOK 640000 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big440_0 : RangeOK 27648 0 6144 :=
  wide_ok (n:=48) (by decide +kernel)

lemma big440_1 : RangeOK 27648 6144 640 :=
  wide_ok (n:=5) (by decide +kernel)

lemma big441_0 : RangeOK 82944 0 1792 :=
  wide_ok (n:=14) (by decide +kernel)

lemma big442_0 : RangeOK 2048 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big442_1 : RangeOK 2048 12288 2048 :=
  wide_ok (n:=16) (by decide +kernel)

lemma big443_0 : RangeOK 55296 0 4224 :=
  wide_ok (n:=33) (by decide +kernel)

lemma big444_0 : RangeOK 165888 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big445_0 : RangeOK 8192 0 5504 :=
  wide_ok (n:=43) (by decide +kernel)

lemma big446_0 : RangeOK 221184 0 1664 :=
  wide_ok (n:=13) (by decide +kernel)

lemma big447_0 : RangeOK 16384 0 3456 :=
  wide_ok (n:=27) (by decide +kernel)

lemma big448_0 : RangeOK 65536 0 1408 :=
  wide_ok (n:=11) (by decide +kernel)

end Neighbours.Check
