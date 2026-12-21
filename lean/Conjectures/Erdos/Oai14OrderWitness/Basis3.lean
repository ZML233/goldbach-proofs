import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Coverage certificates for inventory 3. The adjacent ranges meet exactly.
-/

namespace OrderTriple.Witness
open Packed

theorem stockProof3 : rangeStock 3 (firstKey 3) (lastKey 3) crops3 :=
  (stock_cons (stock_checked 3 26388279066624 26388415381504 _ 9 12 c3z0Base.eq c3z0.eq)
    (stock_cons (stock_checked 3 26388415381504 26663156974208 _ 10 12 c3z1Base.eq c3z1.eq)
    (stock_cons (stock_checked 3 26663156974208 27075473833984 _ 10 12 c3z2Base.eq c3z2.eq)
    (stock_cons (stock_checked 3 27075473833984 28174986051584 _ 10 12 c3z3Base.eq c3z3.eq)
    (stock_single (stock_checked 3 28174986051584 35184372088832 _ 8 10 c3z4Base.eq c3z4.eq))))))

theorem bankProof3Row30 : bank 3 30 [b3x30.val,b3x31.val,b3x32.val] :=
  (bank_add (stored_bucket (d:=30) stockProof3 b3x30.eq)
    (bank_add (stored_bucket (d:=31) stockProof3 b3x31.eq)
    (bank_add (stored_bucket (d:=32) stockProof3 b3x32.eq)
    (bank_end (r:=3) (d:=33) (by decide)))))

theorem bankProof3Row15 : bank 3 15 [b3x15.val,b3x16.val,b3x17.val,b3x18.val,b3x19.val,b3x20.val,b3x21.val,b3x22.val,b3x23.val,b3x24.val,b3x25.val,b3x26.val,b3x27.val,b3x28.val,b3x29.val,b3x30.val,b3x31.val,b3x32.val] :=
  (bank_add (stored_bucket (d:=15) stockProof3 b3x15.eq)
    (bank_add (stored_bucket (d:=16) stockProof3 b3x16.eq)
    (bank_add (stored_bucket (d:=17) stockProof3 b3x17.eq)
    (bank_add (stored_bucket (d:=18) stockProof3 b3x18.eq)
    (bank_add (stored_bucket (d:=19) stockProof3 b3x19.eq)
    (bank_add (stored_bucket (d:=20) stockProof3 b3x20.eq)
    (bank_add (stored_bucket (d:=21) stockProof3 b3x21.eq)
    (bank_add (stored_bucket (d:=22) stockProof3 b3x22.eq)
    (bank_add (stored_bucket (d:=23) stockProof3 b3x23.eq)
    (bank_add (stored_bucket (d:=24) stockProof3 b3x24.eq)
    (bank_add (stored_bucket (d:=25) stockProof3 b3x25.eq)
    (bank_add (stored_bucket (d:=26) stockProof3 b3x26.eq)
    (bank_add (stored_bucket (d:=27) stockProof3 b3x27.eq)
    (bank_add (stored_bucket (d:=28) stockProof3 b3x28.eq)
    (bank_add (stored_bucket (d:=29) stockProof3 b3x29.eq)
    bankProof3Row30)))))))))))))))

theorem bankProof3 : bank 3 0 bank3 :=
  (bank_add (stored_bucket (d:=0) stockProof3 b3x0.eq)
    (bank_add (stored_bucket (d:=1) stockProof3 b3x1.eq)
    (bank_add (stored_bucket (d:=2) stockProof3 b3x2.eq)
    (bank_add (stored_bucket (d:=3) stockProof3 b3x3.eq)
    (bank_add (stored_bucket (d:=4) stockProof3 b3x4.eq)
    (bank_add (stored_bucket (d:=5) stockProof3 b3x5.eq)
    (bank_add (stored_bucket (d:=6) stockProof3 b3x6.eq)
    (bank_add (stored_bucket (d:=7) stockProof3 b3x7.eq)
    (bank_add (stored_bucket (d:=8) stockProof3 b3x8.eq)
    (bank_add (stored_bucket (d:=9) stockProof3 b3x9.eq)
    (bank_add (stored_bucket (d:=10) stockProof3 b3x10.eq)
    (bank_add (stored_bucket (d:=11) stockProof3 b3x11.eq)
    (bank_add (stored_bucket (d:=12) stockProof3 b3x12.eq)
    (bank_add (stored_bucket (d:=13) stockProof3 b3x13.eq)
    (bank_add (stored_bucket (d:=14) stockProof3 b3x14.eq)
    bankProof3Row15)))))))))))))))

theorem rowProof3x0 : rowGroup 3 0 0 di3a0 :=
  (group_add (panels_sound (f:=0) bankProof3 0 2 _ 0 p3x0y0Base.eq p3x0y0.eq)
    (group_end (f:=0) (j:=2) (by decide) 3))

theorem rowProof3x1 : rowGroup 3 1 0 di3a1 :=
  (group_add (panels_sound (f:=1) bankProof3 0 4 _ 0 p3x1y0Base.eq p3x1y0.eq)
    (group_end (f:=1) (j:=4) (by decide) 3))

theorem rowProof3x2 : rowGroup 3 2 0 di3a2 :=
  (group_add (panels_sound (f:=2) bankProof3 0 6 _ 0 p3x2y0Base.eq p3x2y0.eq)
    (group_end (f:=2) (j:=6) (by decide) 3))

theorem rowProof3x3 : rowGroup 3 3 0 di3a3 :=
  (group_add (panels_sound (f:=3) bankProof3 0 8 _ 0 p3x3y0Base.eq p3x3y0.eq)
    (group_end (f:=3) (j:=8) (by decide) 3))

theorem rowProof3x4 : rowGroup 3 4 0 di3a4 :=
  (group_add (panels_sound (f:=4) bankProof3 0 10 _ 0 p3x4y0Base.eq p3x4y0.eq)
    (group_end (f:=4) (j:=10) (by decide) 3))

theorem rowProof3x5 : rowGroup 3 5 0 di3a5 :=
  (group_add (panels_sound (f:=5) bankProof3 0 12 _ 0 p3x5y0Base.eq p3x5y0.eq)
    (group_end (f:=5) (j:=12) (by decide) 3))

theorem rowProof3x6 : rowGroup 3 6 0 di3a6 :=
  (group_add (panels_sound (f:=6) bankProof3 0 14 _ 0 p3x6y0Base.eq p3x6y0.eq)
    (group_end (f:=6) (j:=14) (by decide) 3))

theorem rowProof3x7 : rowGroup 3 7 0 di3a7 :=
  (group_add (panels_sound (f:=7) bankProof3 0 16 _ 3 p3x7y0Base.eq p3x7y0.eq)
    (group_end (f:=7) (j:=16) (by decide) 3))

theorem rowProof3x8 : rowGroup 3 8 0 di3a8 :=
  (group_add (panels_sound (f:=8) bankProof3 0 18 _ 3 p3x8y0Base.eq p3x8y0.eq)
    (group_end (f:=8) (j:=18) (by decide) 3))

theorem rowProof3x9 : rowGroup 3 9 0 di3a9 :=
  (group_add (panels_sound (f:=9) bankProof3 0 20 _ 4 p3x9y0Base.eq p3x9y0.eq)
    (group_end (f:=9) (j:=20) (by decide) 3))

theorem rowProof3x10 : rowGroup 3 10 0 di3a10 :=
  (group_add (panels_sound (f:=10) bankProof3 0 22 _ 4 p3x10y0Base.eq p3x10y0.eq)
    (group_end (f:=10) (j:=22) (by decide) 3))

theorem rowProof3x11 : rowGroup 3 11 0 di3a11 :=
  (group_add (panels_sound (f:=11) bankProof3 0 24 _ 5 p3x11y0Base.eq p3x11y0.eq)
    (group_end (f:=11) (j:=24) (by decide) 3))

theorem rowProof3x12 : rowGroup 3 12 0 di3a12 :=
  (group_add (panels_sound (f:=12) bankProof3 0 26 _ 5 p3x12y0Base.eq p3x12y0.eq)
    (group_end (f:=12) (j:=26) (by decide) 3))

theorem rowProof3x13 : rowGroup 3 13 0 di3a13 :=
  (group_add (panels_sound (f:=13) bankProof3 0 28 _ 6 p3x13y0Base.eq p3x13y0.eq)
    (group_end (f:=13) (j:=28) (by decide) 3))

theorem rowProof3x14 : rowGroup 3 14 0 di3a14 :=
  (group_add (panels_sound (f:=14) bankProof3 0 30 _ 7 p3x14y0Base.eq p3x14y0.eq)
    (group_end (f:=14) (j:=30) (by decide) 3))

theorem rowProof3x15 : rowGroup 3 15 0 di3a15 :=
  (group_add (panels_sound (f:=15) bankProof3 0 32 _ 7 p3x15y0Base.eq p3x15y0.eq)
    (group_end (f:=15) (j:=32) (by decide) 3))

theorem rowProof3x16 : rowGroup 3 16 0 di3a16 :=
  (group_add (panels_sound (f:=16) bankProof3 0 34 _ 8 p3x16y0Base.eq p3x16y0.eq)
    (group_end (f:=16) (j:=34) (by decide) 3))

theorem rowProof3x17 : rowGroup 3 17 0 di3a17 :=
  (group_add (panels_sound (f:=17) bankProof3 0 36 _ 8 p3x17y0Base.eq p3x17y0.eq)
    (group_end (f:=17) (j:=36) (by decide) 3))

theorem rowProof3x18 : rowGroup 3 18 0 di3a18 :=
  (group_add (panels_sound (f:=18) bankProof3 0 38 _ 9 p3x18y0Base.eq p3x18y0.eq)
    (group_end (f:=18) (j:=38) (by decide) 3))

theorem rowProof3x19 : rowGroup 3 19 0 di3a19 :=
  (group_add (panels_sound (f:=19) bankProof3 0 40 _ 9 p3x19y0Base.eq p3x19y0.eq)
    (group_end (f:=19) (j:=40) (by decide) 3))

theorem rowProof3x20 : rowGroup 3 20 0 di3a20 :=
  (group_add (panels_sound (f:=20) bankProof3 0 42 _ 10 p3x20y0Base.eq p3x20y0.eq)
    (group_end (f:=20) (j:=42) (by decide) 3))

theorem rowProof3x21 : rowGroup 3 21 0 di3a21 :=
  (group_add (panels_sound (f:=21) bankProof3 0 44 _ 10 p3x21y0Base.eq p3x21y0.eq)
    (group_end (f:=21) (j:=44) (by decide) 3))

theorem rowProof3x22 : rowGroup 3 22 0 di3a22 :=
  (group_add (panels_sound (f:=22) bankProof3 0 46 _ 11 p3x22y0Base.eq p3x22y0.eq)
    (group_end (f:=22) (j:=46) (by decide) 3))

theorem rowProof3x23 : rowGroup 3 23 0 di3a23 :=
  (group_add (panels_sound (f:=23) bankProof3 0 48 _ 11 p3x23y0Base.eq p3x23y0.eq)
    (group_end (f:=23) (j:=48) (by decide) 3))

theorem rowProof3x24 : rowGroup 3 24 0 di3a24 :=
  (group_add (panels_sound (f:=24) bankProof3 0 50 _ 12 p3x24y0Base.eq p3x24y0.eq)
    (group_end (f:=24) (j:=50) (by decide) 3))

theorem rowProof3x25 : rowGroup 3 25 0 di3a25 :=
  (group_add (panels_sound (f:=25) bankProof3 0 52 _ 12 p3x25y0Base.eq p3x25y0.eq)
    (group_end (f:=25) (j:=52) (by decide) 3))

theorem rowProof3x26 : rowGroup 3 26 0 di3a26 :=
  (group_add (panels_sound (f:=26) bankProof3 0 54 _ 13 p3x26y0Base.eq p3x26y0.eq)
    (group_end (f:=26) (j:=54) (by decide) 3))

theorem rowProof3x27 : rowGroup 3 27 0 di3a27 :=
  (group_add (panels_sound (f:=27) bankProof3 0 56 _ 13 p3x27y0Base.eq p3x27y0.eq)
    (group_end (f:=27) (j:=56) (by decide) 3))

theorem rowProof3x28 : rowGroup 3 28 0 di3a28 :=
  (group_add (panels_sound (f:=28) bankProof3 0 58 _ 14 p3x28y0Base.eq p3x28y0.eq)
    (group_end (f:=28) (j:=58) (by decide) 3))

theorem rowProof3x29 : rowGroup 3 29 0 di3a29 :=
  (group_add (panels_sound (f:=29) bankProof3 0 60 _ 14 p3x29y0Base.eq p3x29y0.eq)
    (group_end (f:=29) (j:=60) (by decide) 3))

theorem rowProof3x30 : rowGroup 3 30 0 di3a30 :=
  (group_add (panels_sound (f:=30) bankProof3 0 36 _ 14 p3x30y0Base.eq p3x30y0.eq)
    (group_add (panels_sound (f:=30) bankProof3 36 26 _ 13 p3x30y36Base.eq p3x30y36.eq)
    (group_end (f:=30) (j:=62) (by decide) 3)))

theorem rowProof3x31 : rowGroup 3 31 0 di3a31 :=
  (group_add (panels_sound (f:=31) bankProof3 0 23 _ 14 p3x31y0Base.eq p3x31y0.eq)
    (group_add (panels_sound (f:=31) bankProof3 23 39 _ 14 p3x31y23Base.eq p3x31y23.eq)
    (group_add (panels_sound (f:=31) bankProof3 62 2 _ 12 p3x31y62Base.eq p3x31y62.eq)
    (group_end (f:=31) (j:=64) (by decide) 3))))

theorem rowProof3x32 : rowGroup 3 32 0 di3a32 :=
  (group_add (panels_sound (f:=32) bankProof3 0 15 _ 14 p3x32y0Base.eq p3x32y0.eq)
    (group_add (panels_sound (f:=32) bankProof3 15 20 _ 14 p3x32y15Base.eq p3x32y15.eq)
    (group_add (panels_sound (f:=32) bankProof3 35 31 _ 14 p3x32y35Base.eq p3x32y35.eq)
    (group_end (f:=32) (j:=66) (by decide) 3))))

theorem marketProof3Row30 : sweepBank 3 30 [di3a30,di3a31,di3a32] :=
  (sweep_add rowProof3x30
    (sweep_add rowProof3x31
    (sweep_add rowProof3x32
    (sweep_end (r:=3) (f:=33) (by decide)))))

theorem marketProof3Row15 : sweepBank 3 15 [di3a15,di3a16,di3a17,di3a18,di3a19,di3a20,di3a21,di3a22,di3a23,di3a24,di3a25,di3a26,di3a27,di3a28,di3a29,di3a30,di3a31,di3a32] :=
  (sweep_add rowProof3x15
    (sweep_add rowProof3x16
    (sweep_add rowProof3x17
    (sweep_add rowProof3x18
    (sweep_add rowProof3x19
    (sweep_add rowProof3x20
    (sweep_add rowProof3x21
    (sweep_add rowProof3x22
    (sweep_add rowProof3x23
    (sweep_add rowProof3x24
    (sweep_add rowProof3x25
    (sweep_add rowProof3x26
    (sweep_add rowProof3x27
    (sweep_add rowProof3x28
    (sweep_add rowProof3x29
    marketProof3Row30)))))))))))))))

theorem marketProof3 : sweepBank 3 0 library3 :=
  (sweep_add rowProof3x0
    (sweep_add rowProof3x1
    (sweep_add rowProof3x2
    (sweep_add rowProof3x3
    (sweep_add rowProof3x4
    (sweep_add rowProof3x5
    (sweep_add rowProof3x6
    (sweep_add rowProof3x7
    (sweep_add rowProof3x8
    (sweep_add rowProof3x9
    (sweep_add rowProof3x10
    (sweep_add rowProof3x11
    (sweep_add rowProof3x12
    (sweep_add rowProof3x13
    (sweep_add rowProof3x14
    marketProof3Row15)))))))))))))))

theorem shelfProof3Row240 : shelves 3 240 [s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=240) marketProof3 (by decide) s3x240.eq)
    (shelves_add (stored_shelf (i:=241) marketProof3 (by decide) s3x241.eq)
    (shelves_add (stored_shelf (i:=242) marketProof3 (by decide) s3x242.eq)
    (shelves_add (stored_shelf (i:=243) marketProof3 (by decide) s3x243.eq)
    (shelves_add (stored_shelf (i:=244) marketProof3 (by decide) s3x244.eq)
    (shelves_add (stored_shelf (i:=245) marketProof3 (by decide) s3x245.eq)
    (shelves_add (stored_shelf (i:=246) marketProof3 (by decide) s3x246.eq)
    (shelves_add (stored_shelf (i:=247) marketProof3 (by decide) s3x247.eq)
    (shelves_add (stored_shelf (i:=248) marketProof3 (by decide) s3x248.eq)
    (shelves_add (stored_shelf (i:=249) marketProof3 (by decide) s3x249.eq)
    (shelves_add (stored_shelf (i:=250) marketProof3 (by decide) s3x250.eq)
    (shelves_add (stored_shelf (i:=251) marketProof3 (by decide) s3x251.eq)
    (shelves_add (stored_shelf (i:=252) marketProof3 (by decide) s3x252.eq)
    (shelves_add (stored_shelf (i:=253) marketProof3 (by decide) s3x253.eq)
    (shelves_add (stored_shelf (i:=254) marketProof3 (by decide) s3x254.eq)
    (shelves_add (stored_shelf (i:=255) marketProof3 (by decide) s3x255.eq)
    (shelves_add (stored_shelf (i:=256) marketProof3 (by decide) s3x256.eq)
    (shelves_add (stored_shelf (i:=257) marketProof3 (by decide) s3x257.eq)
    (shelves_add (stored_shelf (i:=258) marketProof3 (by decide) s3x258.eq)
    (shelves_add (stored_shelf (i:=259) marketProof3 (by decide) s3x259.eq)
    (shelves_end (r:=3) (j:=260) (by decide))))))))))))))))))))))

theorem shelfProof3Row220 : shelves 3 220 [s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=220) marketProof3 (by decide) s3x220.eq)
    (shelves_add (stored_shelf (i:=221) marketProof3 (by decide) s3x221.eq)
    (shelves_add (stored_shelf (i:=222) marketProof3 (by decide) s3x222.eq)
    (shelves_add (stored_shelf (i:=223) marketProof3 (by decide) s3x223.eq)
    (shelves_add (stored_shelf (i:=224) marketProof3 (by decide) s3x224.eq)
    (shelves_add (stored_shelf (i:=225) marketProof3 (by decide) s3x225.eq)
    (shelves_add (stored_shelf (i:=226) marketProof3 (by decide) s3x226.eq)
    (shelves_add (stored_shelf (i:=227) marketProof3 (by decide) s3x227.eq)
    (shelves_add (stored_shelf (i:=228) marketProof3 (by decide) s3x228.eq)
    (shelves_add (stored_shelf (i:=229) marketProof3 (by decide) s3x229.eq)
    (shelves_add (stored_shelf (i:=230) marketProof3 (by decide) s3x230.eq)
    (shelves_add (stored_shelf (i:=231) marketProof3 (by decide) s3x231.eq)
    (shelves_add (stored_shelf (i:=232) marketProof3 (by decide) s3x232.eq)
    (shelves_add (stored_shelf (i:=233) marketProof3 (by decide) s3x233.eq)
    (shelves_add (stored_shelf (i:=234) marketProof3 (by decide) s3x234.eq)
    (shelves_add (stored_shelf (i:=235) marketProof3 (by decide) s3x235.eq)
    (shelves_add (stored_shelf (i:=236) marketProof3 (by decide) s3x236.eq)
    (shelves_add (stored_shelf (i:=237) marketProof3 (by decide) s3x237.eq)
    (shelves_add (stored_shelf (i:=238) marketProof3 (by decide) s3x238.eq)
    (shelves_add (stored_shelf (i:=239) marketProof3 (by decide) s3x239.eq)
    shelfProof3Row240))))))))))))))))))))

theorem shelfProof3Row200 : shelves 3 200 [s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=200) marketProof3 (by decide) s3x200.eq)
    (shelves_add (stored_shelf (i:=201) marketProof3 (by decide) s3x201.eq)
    (shelves_add (stored_shelf (i:=202) marketProof3 (by decide) s3x202.eq)
    (shelves_add (stored_shelf (i:=203) marketProof3 (by decide) s3x203.eq)
    (shelves_add (stored_shelf (i:=204) marketProof3 (by decide) s3x204.eq)
    (shelves_add (stored_shelf (i:=205) marketProof3 (by decide) s3x205.eq)
    (shelves_add (stored_shelf (i:=206) marketProof3 (by decide) s3x206.eq)
    (shelves_add (stored_shelf (i:=207) marketProof3 (by decide) s3x207.eq)
    (shelves_add (stored_shelf (i:=208) marketProof3 (by decide) s3x208.eq)
    (shelves_add (stored_shelf (i:=209) marketProof3 (by decide) s3x209.eq)
    (shelves_add (stored_shelf (i:=210) marketProof3 (by decide) s3x210.eq)
    (shelves_add (stored_shelf (i:=211) marketProof3 (by decide) s3x211.eq)
    (shelves_add (stored_shelf (i:=212) marketProof3 (by decide) s3x212.eq)
    (shelves_add (stored_shelf (i:=213) marketProof3 (by decide) s3x213.eq)
    (shelves_add (stored_shelf (i:=214) marketProof3 (by decide) s3x214.eq)
    (shelves_add (stored_shelf (i:=215) marketProof3 (by decide) s3x215.eq)
    (shelves_add (stored_shelf (i:=216) marketProof3 (by decide) s3x216.eq)
    (shelves_add (stored_shelf (i:=217) marketProof3 (by decide) s3x217.eq)
    (shelves_add (stored_shelf (i:=218) marketProof3 (by decide) s3x218.eq)
    (shelves_add (stored_shelf (i:=219) marketProof3 (by decide) s3x219.eq)
    shelfProof3Row220))))))))))))))))))))

theorem shelfProof3Row180 : shelves 3 180 [s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=180) marketProof3 (by decide) s3x180.eq)
    (shelves_add (stored_shelf (i:=181) marketProof3 (by decide) s3x181.eq)
    (shelves_add (stored_shelf (i:=182) marketProof3 (by decide) s3x182.eq)
    (shelves_add (stored_shelf (i:=183) marketProof3 (by decide) s3x183.eq)
    (shelves_add (stored_shelf (i:=184) marketProof3 (by decide) s3x184.eq)
    (shelves_add (stored_shelf (i:=185) marketProof3 (by decide) s3x185.eq)
    (shelves_add (stored_shelf (i:=186) marketProof3 (by decide) s3x186.eq)
    (shelves_add (stored_shelf (i:=187) marketProof3 (by decide) s3x187.eq)
    (shelves_add (stored_shelf (i:=188) marketProof3 (by decide) s3x188.eq)
    (shelves_add (stored_shelf (i:=189) marketProof3 (by decide) s3x189.eq)
    (shelves_add (stored_shelf (i:=190) marketProof3 (by decide) s3x190.eq)
    (shelves_add (stored_shelf (i:=191) marketProof3 (by decide) s3x191.eq)
    (shelves_add (stored_shelf (i:=192) marketProof3 (by decide) s3x192.eq)
    (shelves_add (stored_shelf (i:=193) marketProof3 (by decide) s3x193.eq)
    (shelves_add (stored_shelf (i:=194) marketProof3 (by decide) s3x194.eq)
    (shelves_add (stored_shelf (i:=195) marketProof3 (by decide) s3x195.eq)
    (shelves_add (stored_shelf (i:=196) marketProof3 (by decide) s3x196.eq)
    (shelves_add (stored_shelf (i:=197) marketProof3 (by decide) s3x197.eq)
    (shelves_add (stored_shelf (i:=198) marketProof3 (by decide) s3x198.eq)
    (shelves_add (stored_shelf (i:=199) marketProof3 (by decide) s3x199.eq)
    shelfProof3Row200))))))))))))))))))))

theorem shelfProof3Row160 : shelves 3 160 [s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=160) marketProof3 (by decide) s3x160.eq)
    (shelves_add (stored_shelf (i:=161) marketProof3 (by decide) s3x161.eq)
    (shelves_add (stored_shelf (i:=162) marketProof3 (by decide) s3x162.eq)
    (shelves_add (stored_shelf (i:=163) marketProof3 (by decide) s3x163.eq)
    (shelves_add (stored_shelf (i:=164) marketProof3 (by decide) s3x164.eq)
    (shelves_add (stored_shelf (i:=165) marketProof3 (by decide) s3x165.eq)
    (shelves_add (stored_shelf (i:=166) marketProof3 (by decide) s3x166.eq)
    (shelves_add (stored_shelf (i:=167) marketProof3 (by decide) s3x167.eq)
    (shelves_add (stored_shelf (i:=168) marketProof3 (by decide) s3x168.eq)
    (shelves_add (stored_shelf (i:=169) marketProof3 (by decide) s3x169.eq)
    (shelves_add (stored_shelf (i:=170) marketProof3 (by decide) s3x170.eq)
    (shelves_add (stored_shelf (i:=171) marketProof3 (by decide) s3x171.eq)
    (shelves_add (stored_shelf (i:=172) marketProof3 (by decide) s3x172.eq)
    (shelves_add (stored_shelf (i:=173) marketProof3 (by decide) s3x173.eq)
    (shelves_add (stored_shelf (i:=174) marketProof3 (by decide) s3x174.eq)
    (shelves_add (stored_shelf (i:=175) marketProof3 (by decide) s3x175.eq)
    (shelves_add (stored_shelf (i:=176) marketProof3 (by decide) s3x176.eq)
    (shelves_add (stored_shelf (i:=177) marketProof3 (by decide) s3x177.eq)
    (shelves_add (stored_shelf (i:=178) marketProof3 (by decide) s3x178.eq)
    (shelves_add (stored_shelf (i:=179) marketProof3 (by decide) s3x179.eq)
    shelfProof3Row180))))))))))))))))))))

theorem shelfProof3Row140 : shelves 3 140 [s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=140) marketProof3 (by decide) s3x140.eq)
    (shelves_add (stored_shelf (i:=141) marketProof3 (by decide) s3x141.eq)
    (shelves_add (stored_shelf (i:=142) marketProof3 (by decide) s3x142.eq)
    (shelves_add (stored_shelf (i:=143) marketProof3 (by decide) s3x143.eq)
    (shelves_add (stored_shelf (i:=144) marketProof3 (by decide) s3x144.eq)
    (shelves_add (stored_shelf (i:=145) marketProof3 (by decide) s3x145.eq)
    (shelves_add (stored_shelf (i:=146) marketProof3 (by decide) s3x146.eq)
    (shelves_add (stored_shelf (i:=147) marketProof3 (by decide) s3x147.eq)
    (shelves_add (stored_shelf (i:=148) marketProof3 (by decide) s3x148.eq)
    (shelves_add (stored_shelf (i:=149) marketProof3 (by decide) s3x149.eq)
    (shelves_add (stored_shelf (i:=150) marketProof3 (by decide) s3x150.eq)
    (shelves_add (stored_shelf (i:=151) marketProof3 (by decide) s3x151.eq)
    (shelves_add (stored_shelf (i:=152) marketProof3 (by decide) s3x152.eq)
    (shelves_add (stored_shelf (i:=153) marketProof3 (by decide) s3x153.eq)
    (shelves_add (stored_shelf (i:=154) marketProof3 (by decide) s3x154.eq)
    (shelves_add (stored_shelf (i:=155) marketProof3 (by decide) s3x155.eq)
    (shelves_add (stored_shelf (i:=156) marketProof3 (by decide) s3x156.eq)
    (shelves_add (stored_shelf (i:=157) marketProof3 (by decide) s3x157.eq)
    (shelves_add (stored_shelf (i:=158) marketProof3 (by decide) s3x158.eq)
    (shelves_add (stored_shelf (i:=159) marketProof3 (by decide) s3x159.eq)
    shelfProof3Row160))))))))))))))))))))

theorem shelfProof3Row120 : shelves 3 120 [s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=120) marketProof3 (by decide) s3x120.eq)
    (shelves_add (stored_shelf (i:=121) marketProof3 (by decide) s3x121.eq)
    (shelves_add (stored_shelf (i:=122) marketProof3 (by decide) s3x122.eq)
    (shelves_add (stored_shelf (i:=123) marketProof3 (by decide) s3x123.eq)
    (shelves_add (stored_shelf (i:=124) marketProof3 (by decide) s3x124.eq)
    (shelves_add (stored_shelf (i:=125) marketProof3 (by decide) s3x125.eq)
    (shelves_add (stored_shelf (i:=126) marketProof3 (by decide) s3x126.eq)
    (shelves_add (stored_shelf (i:=127) marketProof3 (by decide) s3x127.eq)
    (shelves_add (stored_shelf (i:=128) marketProof3 (by decide) s3x128.eq)
    (shelves_add (stored_shelf (i:=129) marketProof3 (by decide) s3x129.eq)
    (shelves_add (stored_shelf (i:=130) marketProof3 (by decide) s3x130.eq)
    (shelves_add (stored_shelf (i:=131) marketProof3 (by decide) s3x131.eq)
    (shelves_add (stored_shelf (i:=132) marketProof3 (by decide) s3x132.eq)
    (shelves_add (stored_shelf (i:=133) marketProof3 (by decide) s3x133.eq)
    (shelves_add (stored_shelf (i:=134) marketProof3 (by decide) s3x134.eq)
    (shelves_add (stored_shelf (i:=135) marketProof3 (by decide) s3x135.eq)
    (shelves_add (stored_shelf (i:=136) marketProof3 (by decide) s3x136.eq)
    (shelves_add (stored_shelf (i:=137) marketProof3 (by decide) s3x137.eq)
    (shelves_add (stored_shelf (i:=138) marketProof3 (by decide) s3x138.eq)
    (shelves_add (stored_shelf (i:=139) marketProof3 (by decide) s3x139.eq)
    shelfProof3Row140))))))))))))))))))))

theorem shelfProof3Row100 : shelves 3 100 [s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=100) marketProof3 (by decide) s3x100.eq)
    (shelves_add (stored_shelf (i:=101) marketProof3 (by decide) s3x101.eq)
    (shelves_add (stored_shelf (i:=102) marketProof3 (by decide) s3x102.eq)
    (shelves_add (stored_shelf (i:=103) marketProof3 (by decide) s3x103.eq)
    (shelves_add (stored_shelf (i:=104) marketProof3 (by decide) s3x104.eq)
    (shelves_add (stored_shelf (i:=105) marketProof3 (by decide) s3x105.eq)
    (shelves_add (stored_shelf (i:=106) marketProof3 (by decide) s3x106.eq)
    (shelves_add (stored_shelf (i:=107) marketProof3 (by decide) s3x107.eq)
    (shelves_add (stored_shelf (i:=108) marketProof3 (by decide) s3x108.eq)
    (shelves_add (stored_shelf (i:=109) marketProof3 (by decide) s3x109.eq)
    (shelves_add (stored_shelf (i:=110) marketProof3 (by decide) s3x110.eq)
    (shelves_add (stored_shelf (i:=111) marketProof3 (by decide) s3x111.eq)
    (shelves_add (stored_shelf (i:=112) marketProof3 (by decide) s3x112.eq)
    (shelves_add (stored_shelf (i:=113) marketProof3 (by decide) s3x113.eq)
    (shelves_add (stored_shelf (i:=114) marketProof3 (by decide) s3x114.eq)
    (shelves_add (stored_shelf (i:=115) marketProof3 (by decide) s3x115.eq)
    (shelves_add (stored_shelf (i:=116) marketProof3 (by decide) s3x116.eq)
    (shelves_add (stored_shelf (i:=117) marketProof3 (by decide) s3x117.eq)
    (shelves_add (stored_shelf (i:=118) marketProof3 (by decide) s3x118.eq)
    (shelves_add (stored_shelf (i:=119) marketProof3 (by decide) s3x119.eq)
    shelfProof3Row120))))))))))))))))))))

theorem shelfProof3Row80 : shelves 3 80 [s3x80.val,s3x81.val,s3x82.val,s3x83.val,s3x84.val,s3x85.val,s3x86.val,s3x87.val,s3x88.val,s3x89.val,s3x90.val,s3x91.val,s3x92.val,s3x93.val,s3x94.val,s3x95.val,s3x96.val,s3x97.val,s3x98.val,s3x99.val,s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=80) marketProof3 (by decide) s3x80.eq)
    (shelves_add (stored_shelf (i:=81) marketProof3 (by decide) s3x81.eq)
    (shelves_add (stored_shelf (i:=82) marketProof3 (by decide) s3x82.eq)
    (shelves_add (stored_shelf (i:=83) marketProof3 (by decide) s3x83.eq)
    (shelves_add (stored_shelf (i:=84) marketProof3 (by decide) s3x84.eq)
    (shelves_add (stored_shelf (i:=85) marketProof3 (by decide) s3x85.eq)
    (shelves_add (stored_shelf (i:=86) marketProof3 (by decide) s3x86.eq)
    (shelves_add (stored_shelf (i:=87) marketProof3 (by decide) s3x87.eq)
    (shelves_add (stored_shelf (i:=88) marketProof3 (by decide) s3x88.eq)
    (shelves_add (stored_shelf (i:=89) marketProof3 (by decide) s3x89.eq)
    (shelves_add (stored_shelf (i:=90) marketProof3 (by decide) s3x90.eq)
    (shelves_add (stored_shelf (i:=91) marketProof3 (by decide) s3x91.eq)
    (shelves_add (stored_shelf (i:=92) marketProof3 (by decide) s3x92.eq)
    (shelves_add (stored_shelf (i:=93) marketProof3 (by decide) s3x93.eq)
    (shelves_add (stored_shelf (i:=94) marketProof3 (by decide) s3x94.eq)
    (shelves_add (stored_shelf (i:=95) marketProof3 (by decide) s3x95.eq)
    (shelves_add (stored_shelf (i:=96) marketProof3 (by decide) s3x96.eq)
    (shelves_add (stored_shelf (i:=97) marketProof3 (by decide) s3x97.eq)
    (shelves_add (stored_shelf (i:=98) marketProof3 (by decide) s3x98.eq)
    (shelves_add (stored_shelf (i:=99) marketProof3 (by decide) s3x99.eq)
    shelfProof3Row100))))))))))))))))))))

theorem shelfProof3Row60 : shelves 3 60 [s3x60.val,s3x61.val,s3x62.val,s3x63.val,s3x64.val,s3x65.val,s3x66.val,s3x67.val,s3x68.val,s3x69.val,s3x70.val,s3x71.val,s3x72.val,s3x73.val,s3x74.val,s3x75.val,s3x76.val,s3x77.val,s3x78.val,s3x79.val,s3x80.val,s3x81.val,s3x82.val,s3x83.val,s3x84.val,s3x85.val,s3x86.val,s3x87.val,s3x88.val,s3x89.val,s3x90.val,s3x91.val,s3x92.val,s3x93.val,s3x94.val,s3x95.val,s3x96.val,s3x97.val,s3x98.val,s3x99.val,s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=60) marketProof3 (by decide) s3x60.eq)
    (shelves_add (stored_shelf (i:=61) marketProof3 (by decide) s3x61.eq)
    (shelves_add (stored_shelf (i:=62) marketProof3 (by decide) s3x62.eq)
    (shelves_add (stored_shelf (i:=63) marketProof3 (by decide) s3x63.eq)
    (shelves_add (stored_shelf (i:=64) marketProof3 (by decide) s3x64.eq)
    (shelves_add (stored_shelf (i:=65) marketProof3 (by decide) s3x65.eq)
    (shelves_add (stored_shelf (i:=66) marketProof3 (by decide) s3x66.eq)
    (shelves_add (stored_shelf (i:=67) marketProof3 (by decide) s3x67.eq)
    (shelves_add (stored_shelf (i:=68) marketProof3 (by decide) s3x68.eq)
    (shelves_add (stored_shelf (i:=69) marketProof3 (by decide) s3x69.eq)
    (shelves_add (stored_shelf (i:=70) marketProof3 (by decide) s3x70.eq)
    (shelves_add (stored_shelf (i:=71) marketProof3 (by decide) s3x71.eq)
    (shelves_add (stored_shelf (i:=72) marketProof3 (by decide) s3x72.eq)
    (shelves_add (stored_shelf (i:=73) marketProof3 (by decide) s3x73.eq)
    (shelves_add (stored_shelf (i:=74) marketProof3 (by decide) s3x74.eq)
    (shelves_add (stored_shelf (i:=75) marketProof3 (by decide) s3x75.eq)
    (shelves_add (stored_shelf (i:=76) marketProof3 (by decide) s3x76.eq)
    (shelves_add (stored_shelf (i:=77) marketProof3 (by decide) s3x77.eq)
    (shelves_add (stored_shelf (i:=78) marketProof3 (by decide) s3x78.eq)
    (shelves_add (stored_shelf (i:=79) marketProof3 (by decide) s3x79.eq)
    shelfProof3Row80))))))))))))))))))))

theorem shelfProof3Row40 : shelves 3 40 [s3x40.val,s3x41.val,s3x42.val,s3x43.val,s3x44.val,s3x45.val,s3x46.val,s3x47.val,s3x48.val,s3x49.val,s3x50.val,s3x51.val,s3x52.val,s3x53.val,s3x54.val,s3x55.val,s3x56.val,s3x57.val,s3x58.val,s3x59.val,s3x60.val,s3x61.val,s3x62.val,s3x63.val,s3x64.val,s3x65.val,s3x66.val,s3x67.val,s3x68.val,s3x69.val,s3x70.val,s3x71.val,s3x72.val,s3x73.val,s3x74.val,s3x75.val,s3x76.val,s3x77.val,s3x78.val,s3x79.val,s3x80.val,s3x81.val,s3x82.val,s3x83.val,s3x84.val,s3x85.val,s3x86.val,s3x87.val,s3x88.val,s3x89.val,s3x90.val,s3x91.val,s3x92.val,s3x93.val,s3x94.val,s3x95.val,s3x96.val,s3x97.val,s3x98.val,s3x99.val,s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=40) marketProof3 (by decide) s3x40.eq)
    (shelves_add (stored_shelf (i:=41) marketProof3 (by decide) s3x41.eq)
    (shelves_add (stored_shelf (i:=42) marketProof3 (by decide) s3x42.eq)
    (shelves_add (stored_shelf (i:=43) marketProof3 (by decide) s3x43.eq)
    (shelves_add (stored_shelf (i:=44) marketProof3 (by decide) s3x44.eq)
    (shelves_add (stored_shelf (i:=45) marketProof3 (by decide) s3x45.eq)
    (shelves_add (stored_shelf (i:=46) marketProof3 (by decide) s3x46.eq)
    (shelves_add (stored_shelf (i:=47) marketProof3 (by decide) s3x47.eq)
    (shelves_add (stored_shelf (i:=48) marketProof3 (by decide) s3x48.eq)
    (shelves_add (stored_shelf (i:=49) marketProof3 (by decide) s3x49.eq)
    (shelves_add (stored_shelf (i:=50) marketProof3 (by decide) s3x50.eq)
    (shelves_add (stored_shelf (i:=51) marketProof3 (by decide) s3x51.eq)
    (shelves_add (stored_shelf (i:=52) marketProof3 (by decide) s3x52.eq)
    (shelves_add (stored_shelf (i:=53) marketProof3 (by decide) s3x53.eq)
    (shelves_add (stored_shelf (i:=54) marketProof3 (by decide) s3x54.eq)
    (shelves_add (stored_shelf (i:=55) marketProof3 (by decide) s3x55.eq)
    (shelves_add (stored_shelf (i:=56) marketProof3 (by decide) s3x56.eq)
    (shelves_add (stored_shelf (i:=57) marketProof3 (by decide) s3x57.eq)
    (shelves_add (stored_shelf (i:=58) marketProof3 (by decide) s3x58.eq)
    (shelves_add (stored_shelf (i:=59) marketProof3 (by decide) s3x59.eq)
    shelfProof3Row60))))))))))))))))))))

theorem shelfProof3Row20 : shelves 3 20 [s3x20.val,s3x21.val,s3x22.val,s3x23.val,s3x24.val,s3x25.val,s3x26.val,s3x27.val,s3x28.val,s3x29.val,s3x30.val,s3x31.val,s3x32.val,s3x33.val,s3x34.val,s3x35.val,s3x36.val,s3x37.val,s3x38.val,s3x39.val,s3x40.val,s3x41.val,s3x42.val,s3x43.val,s3x44.val,s3x45.val,s3x46.val,s3x47.val,s3x48.val,s3x49.val,s3x50.val,s3x51.val,s3x52.val,s3x53.val,s3x54.val,s3x55.val,s3x56.val,s3x57.val,s3x58.val,s3x59.val,s3x60.val,s3x61.val,s3x62.val,s3x63.val,s3x64.val,s3x65.val,s3x66.val,s3x67.val,s3x68.val,s3x69.val,s3x70.val,s3x71.val,s3x72.val,s3x73.val,s3x74.val,s3x75.val,s3x76.val,s3x77.val,s3x78.val,s3x79.val,s3x80.val,s3x81.val,s3x82.val,s3x83.val,s3x84.val,s3x85.val,s3x86.val,s3x87.val,s3x88.val,s3x89.val,s3x90.val,s3x91.val,s3x92.val,s3x93.val,s3x94.val,s3x95.val,s3x96.val,s3x97.val,s3x98.val,s3x99.val,s3x100.val,s3x101.val,s3x102.val,s3x103.val,s3x104.val,s3x105.val,s3x106.val,s3x107.val,s3x108.val,s3x109.val,s3x110.val,s3x111.val,s3x112.val,s3x113.val,s3x114.val,s3x115.val,s3x116.val,s3x117.val,s3x118.val,s3x119.val,s3x120.val,s3x121.val,s3x122.val,s3x123.val,s3x124.val,s3x125.val,s3x126.val,s3x127.val,s3x128.val,s3x129.val,s3x130.val,s3x131.val,s3x132.val,s3x133.val,s3x134.val,s3x135.val,s3x136.val,s3x137.val,s3x138.val,s3x139.val,s3x140.val,s3x141.val,s3x142.val,s3x143.val,s3x144.val,s3x145.val,s3x146.val,s3x147.val,s3x148.val,s3x149.val,s3x150.val,s3x151.val,s3x152.val,s3x153.val,s3x154.val,s3x155.val,s3x156.val,s3x157.val,s3x158.val,s3x159.val,s3x160.val,s3x161.val,s3x162.val,s3x163.val,s3x164.val,s3x165.val,s3x166.val,s3x167.val,s3x168.val,s3x169.val,s3x170.val,s3x171.val,s3x172.val,s3x173.val,s3x174.val,s3x175.val,s3x176.val,s3x177.val,s3x178.val,s3x179.val,s3x180.val,s3x181.val,s3x182.val,s3x183.val,s3x184.val,s3x185.val,s3x186.val,s3x187.val,s3x188.val,s3x189.val,s3x190.val,s3x191.val,s3x192.val,s3x193.val,s3x194.val,s3x195.val,s3x196.val,s3x197.val,s3x198.val,s3x199.val,s3x200.val,s3x201.val,s3x202.val,s3x203.val,s3x204.val,s3x205.val,s3x206.val,s3x207.val,s3x208.val,s3x209.val,s3x210.val,s3x211.val,s3x212.val,s3x213.val,s3x214.val,s3x215.val,s3x216.val,s3x217.val,s3x218.val,s3x219.val,s3x220.val,s3x221.val,s3x222.val,s3x223.val,s3x224.val,s3x225.val,s3x226.val,s3x227.val,s3x228.val,s3x229.val,s3x230.val,s3x231.val,s3x232.val,s3x233.val,s3x234.val,s3x235.val,s3x236.val,s3x237.val,s3x238.val,s3x239.val,s3x240.val,s3x241.val,s3x242.val,s3x243.val,s3x244.val,s3x245.val,s3x246.val,s3x247.val,s3x248.val,s3x249.val,s3x250.val,s3x251.val,s3x252.val,s3x253.val,s3x254.val,s3x255.val,s3x256.val,s3x257.val,s3x258.val,s3x259.val] :=
  (shelves_add (stored_shelf (i:=20) marketProof3 (by decide) s3x20.eq)
    (shelves_add (stored_shelf (i:=21) marketProof3 (by decide) s3x21.eq)
    (shelves_add (stored_shelf (i:=22) marketProof3 (by decide) s3x22.eq)
    (shelves_add (stored_shelf (i:=23) marketProof3 (by decide) s3x23.eq)
    (shelves_add (stored_shelf (i:=24) marketProof3 (by decide) s3x24.eq)
    (shelves_add (stored_shelf (i:=25) marketProof3 (by decide) s3x25.eq)
    (shelves_add (stored_shelf (i:=26) marketProof3 (by decide) s3x26.eq)
    (shelves_add (stored_shelf (i:=27) marketProof3 (by decide) s3x27.eq)
    (shelves_add (stored_shelf (i:=28) marketProof3 (by decide) s3x28.eq)
    (shelves_add (stored_shelf (i:=29) marketProof3 (by decide) s3x29.eq)
    (shelves_add (stored_shelf (i:=30) marketProof3 (by decide) s3x30.eq)
    (shelves_add (stored_shelf (i:=31) marketProof3 (by decide) s3x31.eq)
    (shelves_add (stored_shelf (i:=32) marketProof3 (by decide) s3x32.eq)
    (shelves_add (stored_shelf (i:=33) marketProof3 (by decide) s3x33.eq)
    (shelves_add (stored_shelf (i:=34) marketProof3 (by decide) s3x34.eq)
    (shelves_add (stored_shelf (i:=35) marketProof3 (by decide) s3x35.eq)
    (shelves_add (stored_shelf (i:=36) marketProof3 (by decide) s3x36.eq)
    (shelves_add (stored_shelf (i:=37) marketProof3 (by decide) s3x37.eq)
    (shelves_add (stored_shelf (i:=38) marketProof3 (by decide) s3x38.eq)
    (shelves_add (stored_shelf (i:=39) marketProof3 (by decide) s3x39.eq)
    shelfProof3Row40))))))))))))))))))))

theorem shelfProof3 : shelves 3 0 shelves3 :=
  (shelves_add (stored_shelf (i:=0) marketProof3 (by decide) s3x0.eq)
    (shelves_add (stored_shelf (i:=1) marketProof3 (by decide) s3x1.eq)
    (shelves_add (stored_shelf (i:=2) marketProof3 (by decide) s3x2.eq)
    (shelves_add (stored_shelf (i:=3) marketProof3 (by decide) s3x3.eq)
    (shelves_add (stored_shelf (i:=4) marketProof3 (by decide) s3x4.eq)
    (shelves_add (stored_shelf (i:=5) marketProof3 (by decide) s3x5.eq)
    (shelves_add (stored_shelf (i:=6) marketProof3 (by decide) s3x6.eq)
    (shelves_add (stored_shelf (i:=7) marketProof3 (by decide) s3x7.eq)
    (shelves_add (stored_shelf (i:=8) marketProof3 (by decide) s3x8.eq)
    (shelves_add (stored_shelf (i:=9) marketProof3 (by decide) s3x9.eq)
    (shelves_add (stored_shelf (i:=10) marketProof3 (by decide) s3x10.eq)
    (shelves_add (stored_shelf (i:=11) marketProof3 (by decide) s3x11.eq)
    (shelves_add (stored_shelf (i:=12) marketProof3 (by decide) s3x12.eq)
    (shelves_add (stored_shelf (i:=13) marketProof3 (by decide) s3x13.eq)
    (shelves_add (stored_shelf (i:=14) marketProof3 (by decide) s3x14.eq)
    (shelves_add (stored_shelf (i:=15) marketProof3 (by decide) s3x15.eq)
    (shelves_add (stored_shelf (i:=16) marketProof3 (by decide) s3x16.eq)
    (shelves_add (stored_shelf (i:=17) marketProof3 (by decide) s3x17.eq)
    (shelves_add (stored_shelf (i:=18) marketProof3 (by decide) s3x18.eq)
    (shelves_add (stored_shelf (i:=19) marketProof3 (by decide) s3x19.eq)
    shelfProof3Row20))))))))))))))))))))

end OrderTriple.Witness
