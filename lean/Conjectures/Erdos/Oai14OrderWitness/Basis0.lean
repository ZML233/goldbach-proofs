import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Inv0
/-
SPDX-License-Identifier: Apache-2.0

Coverage certificates for inventory 0. The adjacent ranges meet exactly.
-/

namespace OrderTriple.Witness
open Packed

theorem stockProof0 : rangeStock 0 (firstKey 0) (lastKey 0) crops0 :=
  (stock_cons (stock_checked 0 0 163840 _ 5 12 c0z0Base.eq c0z0.eq)
    (stock_cons (stock_checked 0 163840 3758161920 _ 10 12 c0z1Base.eq c0z1.eq)
    (stock_cons (stock_checked 0 3758161920 274877906944 _ 10 12 c0z2Base.eq c0z2.eq)
    (stock_cons (stock_checked 0 274877906944 279843962880 _ 9 12 c0z3Base.eq c0z3.eq)
    (stock_cons (stock_checked 0 279843962880 550158663680 _ 10 12 c0z4Base.eq c0z4.eq)
    (stock_cons (stock_checked 0 550158663680 1099511627904 _ 10 12 c0z5Base.eq c0z5.eq)
    (stock_single (stock_checked 0 1099511627904 8796093022208 _ 10 12 c0z6Base.eq c0z6.eq))))))))

theorem bankProof0Row30 : bank 0 30 [b0x30.val,b0x31.val,b0x32.val] :=
  (bank_add (stored_bucket (d:=30) stockProof0 b0x30.eq)
    (bank_add (stored_bucket (d:=31) stockProof0 b0x31.eq)
    (bank_add (stored_bucket (d:=32) stockProof0 b0x32.eq)
    (bank_end (r:=0) (d:=33) (by decide)))))

theorem bankProof0Row15 : bank 0 15 [b0x15.val,b0x16.val,b0x17.val,b0x18.val,b0x19.val,b0x20.val,b0x21.val,b0x22.val,b0x23.val,b0x24.val,b0x25.val,b0x26.val,b0x27.val,b0x28.val,b0x29.val,b0x30.val,b0x31.val,b0x32.val] :=
  (bank_add (stored_bucket (d:=15) stockProof0 b0x15.eq)
    (bank_add (stored_bucket (d:=16) stockProof0 b0x16.eq)
    (bank_add (stored_bucket (d:=17) stockProof0 b0x17.eq)
    (bank_add (stored_bucket (d:=18) stockProof0 b0x18.eq)
    (bank_add (stored_bucket (d:=19) stockProof0 b0x19.eq)
    (bank_add (stored_bucket (d:=20) stockProof0 b0x20.eq)
    (bank_add (stored_bucket (d:=21) stockProof0 b0x21.eq)
    (bank_add (stored_bucket (d:=22) stockProof0 b0x22.eq)
    (bank_add (stored_bucket (d:=23) stockProof0 b0x23.eq)
    (bank_add (stored_bucket (d:=24) stockProof0 b0x24.eq)
    (bank_add (stored_bucket (d:=25) stockProof0 b0x25.eq)
    (bank_add (stored_bucket (d:=26) stockProof0 b0x26.eq)
    (bank_add (stored_bucket (d:=27) stockProof0 b0x27.eq)
    (bank_add (stored_bucket (d:=28) stockProof0 b0x28.eq)
    (bank_add (stored_bucket (d:=29) stockProof0 b0x29.eq)
    bankProof0Row30)))))))))))))))

theorem bankProof0 : bank 0 0 bank0 :=
  (bank_add (stored_bucket (d:=0) stockProof0 b0x0.eq)
    (bank_add (stored_bucket (d:=1) stockProof0 b0x1.eq)
    (bank_add (stored_bucket (d:=2) stockProof0 b0x2.eq)
    (bank_add (stored_bucket (d:=3) stockProof0 b0x3.eq)
    (bank_add (stored_bucket (d:=4) stockProof0 b0x4.eq)
    (bank_add (stored_bucket (d:=5) stockProof0 b0x5.eq)
    (bank_add (stored_bucket (d:=6) stockProof0 b0x6.eq)
    (bank_add (stored_bucket (d:=7) stockProof0 b0x7.eq)
    (bank_add (stored_bucket (d:=8) stockProof0 b0x8.eq)
    (bank_add (stored_bucket (d:=9) stockProof0 b0x9.eq)
    (bank_add (stored_bucket (d:=10) stockProof0 b0x10.eq)
    (bank_add (stored_bucket (d:=11) stockProof0 b0x11.eq)
    (bank_add (stored_bucket (d:=12) stockProof0 b0x12.eq)
    (bank_add (stored_bucket (d:=13) stockProof0 b0x13.eq)
    (bank_add (stored_bucket (d:=14) stockProof0 b0x14.eq)
    bankProof0Row15)))))))))))))))

theorem rowProof0x0 : rowGroup 0 0 0 di0a0 :=
  (group_add (panels_sound (f:=0) bankProof0 0 2 _ 0 p0x0y0Base.eq p0x0y0.eq)
    (group_end (f:=0) (j:=2) (by decide) 0))

theorem rowProof0x1 : rowGroup 0 1 0 di0a1 :=
  (group_add (panels_sound (f:=1) bankProof0 0 4 _ 0 p0x1y0Base.eq p0x1y0.eq)
    (group_end (f:=1) (j:=4) (by decide) 0))

theorem rowProof0x2 : rowGroup 0 2 0 di0a2 :=
  (group_add (panels_sound (f:=2) bankProof0 0 6 _ 0 p0x2y0Base.eq p0x2y0.eq)
    (group_end (f:=2) (j:=6) (by decide) 0))

theorem rowProof0x3 : rowGroup 0 3 0 di0a3 :=
  (group_add (panels_sound (f:=3) bankProof0 0 8 _ 0 p0x3y0Base.eq p0x3y0.eq)
    (group_end (f:=3) (j:=8) (by decide) 0))

theorem rowProof0x4 : rowGroup 0 4 0 di0a4 :=
  (group_add (panels_sound (f:=4) bankProof0 0 10 _ 1 p0x4y0Base.eq p0x4y0.eq)
    (group_end (f:=4) (j:=10) (by decide) 0))

theorem rowProof0x5 : rowGroup 0 5 0 di0a5 :=
  (group_add (panels_sound (f:=5) bankProof0 0 12 _ 2 p0x5y0Base.eq p0x5y0.eq)
    (group_end (f:=5) (j:=12) (by decide) 0))

theorem rowProof0x6 : rowGroup 0 6 0 di0a6 :=
  (group_add (panels_sound (f:=6) bankProof0 0 14 _ 2 p0x6y0Base.eq p0x6y0.eq)
    (group_end (f:=6) (j:=14) (by decide) 0))

theorem rowProof0x7 : rowGroup 0 7 0 di0a7 :=
  (group_add (panels_sound (f:=7) bankProof0 0 16 _ 3 p0x7y0Base.eq p0x7y0.eq)
    (group_end (f:=7) (j:=16) (by decide) 0))

theorem rowProof0x8 : rowGroup 0 8 0 di0a8 :=
  (group_add (panels_sound (f:=8) bankProof0 0 18 _ 4 p0x8y0Base.eq p0x8y0.eq)
    (group_end (f:=8) (j:=18) (by decide) 0))

theorem rowProof0x9 : rowGroup 0 9 0 di0a9 :=
  (group_add (panels_sound (f:=9) bankProof0 0 20 _ 4 p0x9y0Base.eq p0x9y0.eq)
    (group_end (f:=9) (j:=20) (by decide) 0))

theorem rowProof0x10 : rowGroup 0 10 0 di0a10 :=
  (group_add (panels_sound (f:=10) bankProof0 0 22 _ 5 p0x10y0Base.eq p0x10y0.eq)
    (group_end (f:=10) (j:=22) (by decide) 0))

theorem rowProof0x11 : rowGroup 0 11 0 di0a11 :=
  (group_add (panels_sound (f:=11) bankProof0 0 24 _ 6 p0x11y0Base.eq p0x11y0.eq)
    (group_end (f:=11) (j:=24) (by decide) 0))

theorem rowProof0x12 : rowGroup 0 12 0 di0a12 :=
  (group_add (panels_sound (f:=12) bankProof0 0 26 _ 6 p0x12y0Base.eq p0x12y0.eq)
    (group_end (f:=12) (j:=26) (by decide) 0))

theorem rowProof0x13 : rowGroup 0 13 0 di0a13 :=
  (group_add (panels_sound (f:=13) bankProof0 0 28 _ 7 p0x13y0Base.eq p0x13y0.eq)
    (group_end (f:=13) (j:=28) (by decide) 0))

theorem rowProof0x14 : rowGroup 0 14 0 di0a14 :=
  (group_add (panels_sound (f:=14) bankProof0 0 30 _ 7 p0x14y0Base.eq p0x14y0.eq)
    (group_end (f:=14) (j:=30) (by decide) 0))

theorem rowProof0x15 : rowGroup 0 15 0 di0a15 :=
  (group_add (panels_sound (f:=15) bankProof0 0 32 _ 8 p0x15y0Base.eq p0x15y0.eq)
    (group_end (f:=15) (j:=32) (by decide) 0))

theorem rowProof0x16 : rowGroup 0 16 0 di0a16 :=
  (group_add (panels_sound (f:=16) bankProof0 0 34 _ 8 p0x16y0Base.eq p0x16y0.eq)
    (group_end (f:=16) (j:=34) (by decide) 0))

theorem rowProof0x17 : rowGroup 0 17 0 di0a17 :=
  (group_add (panels_sound (f:=17) bankProof0 0 36 _ 9 p0x17y0Base.eq p0x17y0.eq)
    (group_end (f:=17) (j:=36) (by decide) 0))

theorem rowProof0x18 : rowGroup 0 18 0 di0a18 :=
  (group_add (panels_sound (f:=18) bankProof0 0 38 _ 9 p0x18y0Base.eq p0x18y0.eq)
    (group_end (f:=18) (j:=38) (by decide) 0))

theorem rowProof0x19 : rowGroup 0 19 0 di0a19 :=
  (group_add (panels_sound (f:=19) bankProof0 0 40 _ 10 p0x19y0Base.eq p0x19y0.eq)
    (group_end (f:=19) (j:=40) (by decide) 0))

theorem rowProof0x20 : rowGroup 0 20 0 di0a20 :=
  (group_add (panels_sound (f:=20) bankProof0 0 42 _ 11 p0x20y0Base.eq p0x20y0.eq)
    (group_end (f:=20) (j:=42) (by decide) 0))

theorem rowProof0x21 : rowGroup 0 21 0 di0a21 :=
  (group_add (panels_sound (f:=21) bankProof0 0 44 _ 11 p0x21y0Base.eq p0x21y0.eq)
    (group_end (f:=21) (j:=44) (by decide) 0))

theorem rowProof0x22 : rowGroup 0 22 0 di0a22 :=
  (group_add (panels_sound (f:=22) bankProof0 0 46 _ 12 p0x22y0Base.eq p0x22y0.eq)
    (group_end (f:=22) (j:=46) (by decide) 0))

theorem rowProof0x23 : rowGroup 0 23 0 di0a23 :=
  (group_add (panels_sound (f:=23) bankProof0 0 48 _ 12 p0x23y0Base.eq p0x23y0.eq)
    (group_end (f:=23) (j:=48) (by decide) 0))

theorem rowProof0x24 : rowGroup 0 24 0 di0a24 :=
  (group_add (panels_sound (f:=24) bankProof0 0 50 _ 13 p0x24y0Base.eq p0x24y0.eq)
    (group_end (f:=24) (j:=50) (by decide) 0))

theorem rowProof0x25 : rowGroup 0 25 0 di0a25 :=
  (group_add (panels_sound (f:=25) bankProof0 0 52 _ 13 p0x25y0Base.eq p0x25y0.eq)
    (group_end (f:=25) (j:=52) (by decide) 0))

theorem rowProof0x26 : rowGroup 0 26 0 di0a26 :=
  (group_add (panels_sound (f:=26) bankProof0 0 54 _ 14 p0x26y0Base.eq p0x26y0.eq)
    (group_end (f:=26) (j:=54) (by decide) 0))

theorem rowProof0x27 : rowGroup 0 27 0 di0a27 :=
  (group_add (panels_sound (f:=27) bankProof0 0 56 _ 14 p0x27y0Base.eq p0x27y0.eq)
    (group_end (f:=27) (j:=56) (by decide) 0))

theorem rowProof0x28 : rowGroup 0 28 0 di0a28 :=
  (group_add (panels_sound (f:=28) bankProof0 0 49 _ 14 p0x28y0Base.eq p0x28y0.eq)
    (group_add (panels_sound (f:=28) bankProof0 49 9 _ 12 p0x28y49Base.eq p0x28y49.eq)
    (group_end (f:=28) (j:=58) (by decide) 0)))

theorem rowProof0x29 : rowGroup 0 29 0 di0a29 :=
  (group_add (panels_sound (f:=29) bankProof0 0 27 _ 14 p0x29y0Base.eq p0x29y0.eq)
    (group_add (panels_sound (f:=29) bankProof0 27 33 _ 14 p0x29y27Base.eq p0x29y27.eq)
    (group_end (f:=29) (j:=60) (by decide) 0)))

theorem rowProof0x30 : rowGroup 0 30 0 di0a30 :=
  (group_add (panels_sound (f:=30) bankProof0 0 17 _ 14 p0x30y0Base.eq p0x30y0.eq)
    (group_add (panels_sound (f:=30) bankProof0 17 29 _ 14 p0x30y17Base.eq p0x30y17.eq)
    (group_add (panels_sound (f:=30) bankProof0 46 16 _ 13 p0x30y46Base.eq p0x30y46.eq)
    (group_end (f:=30) (j:=62) (by decide) 0))))

theorem rowProof0x31 : rowGroup 0 31 0 di0a31 :=
  (group_add (panels_sound (f:=31) bankProof0 0 10 _ 14 p0x31y0Base.eq p0x31y0.eq)
    (group_add (panels_sound (f:=31) bankProof0 10 16 _ 14 p0x31y10Base.eq p0x31y10.eq)
    (group_add (panels_sound (f:=31) bankProof0 26 26 _ 14 p0x31y26Base.eq p0x31y26.eq)
    (group_add (panels_sound (f:=31) bankProof0 52 12 _ 13 p0x31y52Base.eq p0x31y52.eq)
    (group_end (f:=31) (j:=64) (by decide) 0)))))

theorem rowProof0x32 : rowGroup 0 32 0 di0a32 :=
  (group_add (panels_sound (f:=32) bankProof0 0 1 _ 0 p0x32y0Base.eq p0x32y0.eq)
    (group_add (panels_sound (f:=32) bankProof0 1 3 _ 0 p0x32y1Base.eq p0x32y1.eq)
    (group_add (panels_sound (f:=32) bankProof0 4 8 _ 14 p0x32y4Base.eq p0x32y4.eq)
    (group_add (panels_sound (f:=32) bankProof0 12 12 _ 14 p0x32y12Base.eq p0x32y12.eq)
    (group_add (panels_sound (f:=32) bankProof0 24 14 _ 14 p0x32y24Base.eq p0x32y24.eq)
    (group_add (panels_sound (f:=32) bankProof0 38 26 _ 14 p0x32y38Base.eq p0x32y38.eq)
    (group_add (panels_sound (f:=32) bankProof0 64 2 _ 12 p0x32y64Base.eq p0x32y64.eq)
    (group_end (f:=32) (j:=66) (by decide) 0))))))))

theorem marketProof0Row30 : sweepBank 0 30 [di0a30,di0a31,di0a32] :=
  (sweep_add rowProof0x30
    (sweep_add rowProof0x31
    (sweep_add rowProof0x32
    (sweep_end (r:=0) (f:=33) (by decide)))))

theorem marketProof0Row15 : sweepBank 0 15 [di0a15,di0a16,di0a17,di0a18,di0a19,di0a20,di0a21,di0a22,di0a23,di0a24,di0a25,di0a26,di0a27,di0a28,di0a29,di0a30,di0a31,di0a32] :=
  (sweep_add rowProof0x15
    (sweep_add rowProof0x16
    (sweep_add rowProof0x17
    (sweep_add rowProof0x18
    (sweep_add rowProof0x19
    (sweep_add rowProof0x20
    (sweep_add rowProof0x21
    (sweep_add rowProof0x22
    (sweep_add rowProof0x23
    (sweep_add rowProof0x24
    (sweep_add rowProof0x25
    (sweep_add rowProof0x26
    (sweep_add rowProof0x27
    (sweep_add rowProof0x28
    (sweep_add rowProof0x29
    marketProof0Row30)))))))))))))))

theorem marketProof0 : sweepBank 0 0 library0 :=
  (sweep_add rowProof0x0
    (sweep_add rowProof0x1
    (sweep_add rowProof0x2
    (sweep_add rowProof0x3
    (sweep_add rowProof0x4
    (sweep_add rowProof0x5
    (sweep_add rowProof0x6
    (sweep_add rowProof0x7
    (sweep_add rowProof0x8
    (sweep_add rowProof0x9
    (sweep_add rowProof0x10
    (sweep_add rowProof0x11
    (sweep_add rowProof0x12
    (sweep_add rowProof0x13
    (sweep_add rowProof0x14
    marketProof0Row15)))))))))))))))

theorem shelfProof0Row240 : shelves 0 240 [s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=240) marketProof0 (by decide) s0x240.eq)
    (shelves_add (stored_shelf (i:=241) marketProof0 (by decide) s0x241.eq)
    (shelves_add (stored_shelf (i:=242) marketProof0 (by decide) s0x242.eq)
    (shelves_add (stored_shelf (i:=243) marketProof0 (by decide) s0x243.eq)
    (shelves_add (stored_shelf (i:=244) marketProof0 (by decide) s0x244.eq)
    (shelves_add (stored_shelf (i:=245) marketProof0 (by decide) s0x245.eq)
    (shelves_add (stored_shelf (i:=246) marketProof0 (by decide) s0x246.eq)
    (shelves_add (stored_shelf (i:=247) marketProof0 (by decide) s0x247.eq)
    (shelves_add (stored_shelf (i:=248) marketProof0 (by decide) s0x248.eq)
    (shelves_add (stored_shelf (i:=249) marketProof0 (by decide) s0x249.eq)
    (shelves_add (stored_shelf (i:=250) marketProof0 (by decide) s0x250.eq)
    (shelves_add (stored_shelf (i:=251) marketProof0 (by decide) s0x251.eq)
    (shelves_add (stored_shelf (i:=252) marketProof0 (by decide) s0x252.eq)
    (shelves_add (stored_shelf (i:=253) marketProof0 (by decide) s0x253.eq)
    (shelves_add (stored_shelf (i:=254) marketProof0 (by decide) s0x254.eq)
    (shelves_add (stored_shelf (i:=255) marketProof0 (by decide) s0x255.eq)
    (shelves_add (stored_shelf (i:=256) marketProof0 (by decide) s0x256.eq)
    (shelves_add (stored_shelf (i:=257) marketProof0 (by decide) s0x257.eq)
    (shelves_add (stored_shelf (i:=258) marketProof0 (by decide) s0x258.eq)
    (shelves_add (stored_shelf (i:=259) marketProof0 (by decide) s0x259.eq)
    (shelves_end (r:=0) (j:=260) (by decide))))))))))))))))))))))

theorem shelfProof0Row220 : shelves 0 220 [s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=220) marketProof0 (by decide) s0x220.eq)
    (shelves_add (stored_shelf (i:=221) marketProof0 (by decide) s0x221.eq)
    (shelves_add (stored_shelf (i:=222) marketProof0 (by decide) s0x222.eq)
    (shelves_add (stored_shelf (i:=223) marketProof0 (by decide) s0x223.eq)
    (shelves_add (stored_shelf (i:=224) marketProof0 (by decide) s0x224.eq)
    (shelves_add (stored_shelf (i:=225) marketProof0 (by decide) s0x225.eq)
    (shelves_add (stored_shelf (i:=226) marketProof0 (by decide) s0x226.eq)
    (shelves_add (stored_shelf (i:=227) marketProof0 (by decide) s0x227.eq)
    (shelves_add (stored_shelf (i:=228) marketProof0 (by decide) s0x228.eq)
    (shelves_add (stored_shelf (i:=229) marketProof0 (by decide) s0x229.eq)
    (shelves_add (stored_shelf (i:=230) marketProof0 (by decide) s0x230.eq)
    (shelves_add (stored_shelf (i:=231) marketProof0 (by decide) s0x231.eq)
    (shelves_add (stored_shelf (i:=232) marketProof0 (by decide) s0x232.eq)
    (shelves_add (stored_shelf (i:=233) marketProof0 (by decide) s0x233.eq)
    (shelves_add (stored_shelf (i:=234) marketProof0 (by decide) s0x234.eq)
    (shelves_add (stored_shelf (i:=235) marketProof0 (by decide) s0x235.eq)
    (shelves_add (stored_shelf (i:=236) marketProof0 (by decide) s0x236.eq)
    (shelves_add (stored_shelf (i:=237) marketProof0 (by decide) s0x237.eq)
    (shelves_add (stored_shelf (i:=238) marketProof0 (by decide) s0x238.eq)
    (shelves_add (stored_shelf (i:=239) marketProof0 (by decide) s0x239.eq)
    shelfProof0Row240))))))))))))))))))))

theorem shelfProof0Row200 : shelves 0 200 [s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=200) marketProof0 (by decide) s0x200.eq)
    (shelves_add (stored_shelf (i:=201) marketProof0 (by decide) s0x201.eq)
    (shelves_add (stored_shelf (i:=202) marketProof0 (by decide) s0x202.eq)
    (shelves_add (stored_shelf (i:=203) marketProof0 (by decide) s0x203.eq)
    (shelves_add (stored_shelf (i:=204) marketProof0 (by decide) s0x204.eq)
    (shelves_add (stored_shelf (i:=205) marketProof0 (by decide) s0x205.eq)
    (shelves_add (stored_shelf (i:=206) marketProof0 (by decide) s0x206.eq)
    (shelves_add (stored_shelf (i:=207) marketProof0 (by decide) s0x207.eq)
    (shelves_add (stored_shelf (i:=208) marketProof0 (by decide) s0x208.eq)
    (shelves_add (stored_shelf (i:=209) marketProof0 (by decide) s0x209.eq)
    (shelves_add (stored_shelf (i:=210) marketProof0 (by decide) s0x210.eq)
    (shelves_add (stored_shelf (i:=211) marketProof0 (by decide) s0x211.eq)
    (shelves_add (stored_shelf (i:=212) marketProof0 (by decide) s0x212.eq)
    (shelves_add (stored_shelf (i:=213) marketProof0 (by decide) s0x213.eq)
    (shelves_add (stored_shelf (i:=214) marketProof0 (by decide) s0x214.eq)
    (shelves_add (stored_shelf (i:=215) marketProof0 (by decide) s0x215.eq)
    (shelves_add (stored_shelf (i:=216) marketProof0 (by decide) s0x216.eq)
    (shelves_add (stored_shelf (i:=217) marketProof0 (by decide) s0x217.eq)
    (shelves_add (stored_shelf (i:=218) marketProof0 (by decide) s0x218.eq)
    (shelves_add (stored_shelf (i:=219) marketProof0 (by decide) s0x219.eq)
    shelfProof0Row220))))))))))))))))))))

theorem shelfProof0Row180 : shelves 0 180 [s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=180) marketProof0 (by decide) s0x180.eq)
    (shelves_add (stored_shelf (i:=181) marketProof0 (by decide) s0x181.eq)
    (shelves_add (stored_shelf (i:=182) marketProof0 (by decide) s0x182.eq)
    (shelves_add (stored_shelf (i:=183) marketProof0 (by decide) s0x183.eq)
    (shelves_add (stored_shelf (i:=184) marketProof0 (by decide) s0x184.eq)
    (shelves_add (stored_shelf (i:=185) marketProof0 (by decide) s0x185.eq)
    (shelves_add (stored_shelf (i:=186) marketProof0 (by decide) s0x186.eq)
    (shelves_add (stored_shelf (i:=187) marketProof0 (by decide) s0x187.eq)
    (shelves_add (stored_shelf (i:=188) marketProof0 (by decide) s0x188.eq)
    (shelves_add (stored_shelf (i:=189) marketProof0 (by decide) s0x189.eq)
    (shelves_add (stored_shelf (i:=190) marketProof0 (by decide) s0x190.eq)
    (shelves_add (stored_shelf (i:=191) marketProof0 (by decide) s0x191.eq)
    (shelves_add (stored_shelf (i:=192) marketProof0 (by decide) s0x192.eq)
    (shelves_add (stored_shelf (i:=193) marketProof0 (by decide) s0x193.eq)
    (shelves_add (stored_shelf (i:=194) marketProof0 (by decide) s0x194.eq)
    (shelves_add (stored_shelf (i:=195) marketProof0 (by decide) s0x195.eq)
    (shelves_add (stored_shelf (i:=196) marketProof0 (by decide) s0x196.eq)
    (shelves_add (stored_shelf (i:=197) marketProof0 (by decide) s0x197.eq)
    (shelves_add (stored_shelf (i:=198) marketProof0 (by decide) s0x198.eq)
    (shelves_add (stored_shelf (i:=199) marketProof0 (by decide) s0x199.eq)
    shelfProof0Row200))))))))))))))))))))

theorem shelfProof0Row160 : shelves 0 160 [s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=160) marketProof0 (by decide) s0x160.eq)
    (shelves_add (stored_shelf (i:=161) marketProof0 (by decide) s0x161.eq)
    (shelves_add (stored_shelf (i:=162) marketProof0 (by decide) s0x162.eq)
    (shelves_add (stored_shelf (i:=163) marketProof0 (by decide) s0x163.eq)
    (shelves_add (stored_shelf (i:=164) marketProof0 (by decide) s0x164.eq)
    (shelves_add (stored_shelf (i:=165) marketProof0 (by decide) s0x165.eq)
    (shelves_add (stored_shelf (i:=166) marketProof0 (by decide) s0x166.eq)
    (shelves_add (stored_shelf (i:=167) marketProof0 (by decide) s0x167.eq)
    (shelves_add (stored_shelf (i:=168) marketProof0 (by decide) s0x168.eq)
    (shelves_add (stored_shelf (i:=169) marketProof0 (by decide) s0x169.eq)
    (shelves_add (stored_shelf (i:=170) marketProof0 (by decide) s0x170.eq)
    (shelves_add (stored_shelf (i:=171) marketProof0 (by decide) s0x171.eq)
    (shelves_add (stored_shelf (i:=172) marketProof0 (by decide) s0x172.eq)
    (shelves_add (stored_shelf (i:=173) marketProof0 (by decide) s0x173.eq)
    (shelves_add (stored_shelf (i:=174) marketProof0 (by decide) s0x174.eq)
    (shelves_add (stored_shelf (i:=175) marketProof0 (by decide) s0x175.eq)
    (shelves_add (stored_shelf (i:=176) marketProof0 (by decide) s0x176.eq)
    (shelves_add (stored_shelf (i:=177) marketProof0 (by decide) s0x177.eq)
    (shelves_add (stored_shelf (i:=178) marketProof0 (by decide) s0x178.eq)
    (shelves_add (stored_shelf (i:=179) marketProof0 (by decide) s0x179.eq)
    shelfProof0Row180))))))))))))))))))))

theorem shelfProof0Row140 : shelves 0 140 [s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=140) marketProof0 (by decide) s0x140.eq)
    (shelves_add (stored_shelf (i:=141) marketProof0 (by decide) s0x141.eq)
    (shelves_add (stored_shelf (i:=142) marketProof0 (by decide) s0x142.eq)
    (shelves_add (stored_shelf (i:=143) marketProof0 (by decide) s0x143.eq)
    (shelves_add (stored_shelf (i:=144) marketProof0 (by decide) s0x144.eq)
    (shelves_add (stored_shelf (i:=145) marketProof0 (by decide) s0x145.eq)
    (shelves_add (stored_shelf (i:=146) marketProof0 (by decide) s0x146.eq)
    (shelves_add (stored_shelf (i:=147) marketProof0 (by decide) s0x147.eq)
    (shelves_add (stored_shelf (i:=148) marketProof0 (by decide) s0x148.eq)
    (shelves_add (stored_shelf (i:=149) marketProof0 (by decide) s0x149.eq)
    (shelves_add (stored_shelf (i:=150) marketProof0 (by decide) s0x150.eq)
    (shelves_add (stored_shelf (i:=151) marketProof0 (by decide) s0x151.eq)
    (shelves_add (stored_shelf (i:=152) marketProof0 (by decide) s0x152.eq)
    (shelves_add (stored_shelf (i:=153) marketProof0 (by decide) s0x153.eq)
    (shelves_add (stored_shelf (i:=154) marketProof0 (by decide) s0x154.eq)
    (shelves_add (stored_shelf (i:=155) marketProof0 (by decide) s0x155.eq)
    (shelves_add (stored_shelf (i:=156) marketProof0 (by decide) s0x156.eq)
    (shelves_add (stored_shelf (i:=157) marketProof0 (by decide) s0x157.eq)
    (shelves_add (stored_shelf (i:=158) marketProof0 (by decide) s0x158.eq)
    (shelves_add (stored_shelf (i:=159) marketProof0 (by decide) s0x159.eq)
    shelfProof0Row160))))))))))))))))))))

theorem shelfProof0Row120 : shelves 0 120 [s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=120) marketProof0 (by decide) s0x120.eq)
    (shelves_add (stored_shelf (i:=121) marketProof0 (by decide) s0x121.eq)
    (shelves_add (stored_shelf (i:=122) marketProof0 (by decide) s0x122.eq)
    (shelves_add (stored_shelf (i:=123) marketProof0 (by decide) s0x123.eq)
    (shelves_add (stored_shelf (i:=124) marketProof0 (by decide) s0x124.eq)
    (shelves_add (stored_shelf (i:=125) marketProof0 (by decide) s0x125.eq)
    (shelves_add (stored_shelf (i:=126) marketProof0 (by decide) s0x126.eq)
    (shelves_add (stored_shelf (i:=127) marketProof0 (by decide) s0x127.eq)
    (shelves_add (stored_shelf (i:=128) marketProof0 (by decide) s0x128.eq)
    (shelves_add (stored_shelf (i:=129) marketProof0 (by decide) s0x129.eq)
    (shelves_add (stored_shelf (i:=130) marketProof0 (by decide) s0x130.eq)
    (shelves_add (stored_shelf (i:=131) marketProof0 (by decide) s0x131.eq)
    (shelves_add (stored_shelf (i:=132) marketProof0 (by decide) s0x132.eq)
    (shelves_add (stored_shelf (i:=133) marketProof0 (by decide) s0x133.eq)
    (shelves_add (stored_shelf (i:=134) marketProof0 (by decide) s0x134.eq)
    (shelves_add (stored_shelf (i:=135) marketProof0 (by decide) s0x135.eq)
    (shelves_add (stored_shelf (i:=136) marketProof0 (by decide) s0x136.eq)
    (shelves_add (stored_shelf (i:=137) marketProof0 (by decide) s0x137.eq)
    (shelves_add (stored_shelf (i:=138) marketProof0 (by decide) s0x138.eq)
    (shelves_add (stored_shelf (i:=139) marketProof0 (by decide) s0x139.eq)
    shelfProof0Row140))))))))))))))))))))

theorem shelfProof0Row100 : shelves 0 100 [s0x100.val,s0x101.val,s0x102.val,s0x103.val,s0x104.val,s0x105.val,s0x106.val,s0x107.val,s0x108.val,s0x109.val,s0x110.val,s0x111.val,s0x112.val,s0x113.val,s0x114.val,s0x115.val,s0x116.val,s0x117.val,s0x118.val,s0x119.val,s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=100) marketProof0 (by decide) s0x100.eq)
    (shelves_add (stored_shelf (i:=101) marketProof0 (by decide) s0x101.eq)
    (shelves_add (stored_shelf (i:=102) marketProof0 (by decide) s0x102.eq)
    (shelves_add (stored_shelf (i:=103) marketProof0 (by decide) s0x103.eq)
    (shelves_add (stored_shelf (i:=104) marketProof0 (by decide) s0x104.eq)
    (shelves_add (stored_shelf (i:=105) marketProof0 (by decide) s0x105.eq)
    (shelves_add (stored_shelf (i:=106) marketProof0 (by decide) s0x106.eq)
    (shelves_add (stored_shelf (i:=107) marketProof0 (by decide) s0x107.eq)
    (shelves_add (stored_shelf (i:=108) marketProof0 (by decide) s0x108.eq)
    (shelves_add (stored_shelf (i:=109) marketProof0 (by decide) s0x109.eq)
    (shelves_add (stored_shelf (i:=110) marketProof0 (by decide) s0x110.eq)
    (shelves_add (stored_shelf (i:=111) marketProof0 (by decide) s0x111.eq)
    (shelves_add (stored_shelf (i:=112) marketProof0 (by decide) s0x112.eq)
    (shelves_add (stored_shelf (i:=113) marketProof0 (by decide) s0x113.eq)
    (shelves_add (stored_shelf (i:=114) marketProof0 (by decide) s0x114.eq)
    (shelves_add (stored_shelf (i:=115) marketProof0 (by decide) s0x115.eq)
    (shelves_add (stored_shelf (i:=116) marketProof0 (by decide) s0x116.eq)
    (shelves_add (stored_shelf (i:=117) marketProof0 (by decide) s0x117.eq)
    (shelves_add (stored_shelf (i:=118) marketProof0 (by decide) s0x118.eq)
    (shelves_add (stored_shelf (i:=119) marketProof0 (by decide) s0x119.eq)
    shelfProof0Row120))))))))))))))))))))

theorem shelfProof0Row80 : shelves 0 80 [s0x80.val,s0x81.val,s0x82.val,s0x83.val,s0x84.val,s0x85.val,s0x86.val,s0x87.val,s0x88.val,s0x89.val,s0x90.val,s0x91.val,s0x92.val,s0x93.val,s0x94.val,s0x95.val,s0x96.val,s0x97.val,s0x98.val,s0x99.val,s0x100.val,s0x101.val,s0x102.val,s0x103.val,s0x104.val,s0x105.val,s0x106.val,s0x107.val,s0x108.val,s0x109.val,s0x110.val,s0x111.val,s0x112.val,s0x113.val,s0x114.val,s0x115.val,s0x116.val,s0x117.val,s0x118.val,s0x119.val,s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=80) marketProof0 (by decide) s0x80.eq)
    (shelves_add (stored_shelf (i:=81) marketProof0 (by decide) s0x81.eq)
    (shelves_add (stored_shelf (i:=82) marketProof0 (by decide) s0x82.eq)
    (shelves_add (stored_shelf (i:=83) marketProof0 (by decide) s0x83.eq)
    (shelves_add (stored_shelf (i:=84) marketProof0 (by decide) s0x84.eq)
    (shelves_add (stored_shelf (i:=85) marketProof0 (by decide) s0x85.eq)
    (shelves_add (stored_shelf (i:=86) marketProof0 (by decide) s0x86.eq)
    (shelves_add (stored_shelf (i:=87) marketProof0 (by decide) s0x87.eq)
    (shelves_add (stored_shelf (i:=88) marketProof0 (by decide) s0x88.eq)
    (shelves_add (stored_shelf (i:=89) marketProof0 (by decide) s0x89.eq)
    (shelves_add (stored_shelf (i:=90) marketProof0 (by decide) s0x90.eq)
    (shelves_add (stored_shelf (i:=91) marketProof0 (by decide) s0x91.eq)
    (shelves_add (stored_shelf (i:=92) marketProof0 (by decide) s0x92.eq)
    (shelves_add (stored_shelf (i:=93) marketProof0 (by decide) s0x93.eq)
    (shelves_add (stored_shelf (i:=94) marketProof0 (by decide) s0x94.eq)
    (shelves_add (stored_shelf (i:=95) marketProof0 (by decide) s0x95.eq)
    (shelves_add (stored_shelf (i:=96) marketProof0 (by decide) s0x96.eq)
    (shelves_add (stored_shelf (i:=97) marketProof0 (by decide) s0x97.eq)
    (shelves_add (stored_shelf (i:=98) marketProof0 (by decide) s0x98.eq)
    (shelves_add (stored_shelf (i:=99) marketProof0 (by decide) s0x99.eq)
    shelfProof0Row100))))))))))))))))))))

theorem shelfProof0Row60 : shelves 0 60 [s0x60.val,s0x61.val,s0x62.val,s0x63.val,s0x64.val,s0x65.val,s0x66.val,s0x67.val,s0x68.val,s0x69.val,s0x70.val,s0x71.val,s0x72.val,s0x73.val,s0x74.val,s0x75.val,s0x76.val,s0x77.val,s0x78.val,s0x79.val,s0x80.val,s0x81.val,s0x82.val,s0x83.val,s0x84.val,s0x85.val,s0x86.val,s0x87.val,s0x88.val,s0x89.val,s0x90.val,s0x91.val,s0x92.val,s0x93.val,s0x94.val,s0x95.val,s0x96.val,s0x97.val,s0x98.val,s0x99.val,s0x100.val,s0x101.val,s0x102.val,s0x103.val,s0x104.val,s0x105.val,s0x106.val,s0x107.val,s0x108.val,s0x109.val,s0x110.val,s0x111.val,s0x112.val,s0x113.val,s0x114.val,s0x115.val,s0x116.val,s0x117.val,s0x118.val,s0x119.val,s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=60) marketProof0 (by decide) s0x60.eq)
    (shelves_add (stored_shelf (i:=61) marketProof0 (by decide) s0x61.eq)
    (shelves_add (stored_shelf (i:=62) marketProof0 (by decide) s0x62.eq)
    (shelves_add (stored_shelf (i:=63) marketProof0 (by decide) s0x63.eq)
    (shelves_add (stored_shelf (i:=64) marketProof0 (by decide) s0x64.eq)
    (shelves_add (stored_shelf (i:=65) marketProof0 (by decide) s0x65.eq)
    (shelves_add (stored_shelf (i:=66) marketProof0 (by decide) s0x66.eq)
    (shelves_add (stored_shelf (i:=67) marketProof0 (by decide) s0x67.eq)
    (shelves_add (stored_shelf (i:=68) marketProof0 (by decide) s0x68.eq)
    (shelves_add (stored_shelf (i:=69) marketProof0 (by decide) s0x69.eq)
    (shelves_add (stored_shelf (i:=70) marketProof0 (by decide) s0x70.eq)
    (shelves_add (stored_shelf (i:=71) marketProof0 (by decide) s0x71.eq)
    (shelves_add (stored_shelf (i:=72) marketProof0 (by decide) s0x72.eq)
    (shelves_add (stored_shelf (i:=73) marketProof0 (by decide) s0x73.eq)
    (shelves_add (stored_shelf (i:=74) marketProof0 (by decide) s0x74.eq)
    (shelves_add (stored_shelf (i:=75) marketProof0 (by decide) s0x75.eq)
    (shelves_add (stored_shelf (i:=76) marketProof0 (by decide) s0x76.eq)
    (shelves_add (stored_shelf (i:=77) marketProof0 (by decide) s0x77.eq)
    (shelves_add (stored_shelf (i:=78) marketProof0 (by decide) s0x78.eq)
    (shelves_add (stored_shelf (i:=79) marketProof0 (by decide) s0x79.eq)
    shelfProof0Row80))))))))))))))))))))

theorem shelfProof0Row40 : shelves 0 40 [s0x40.val,s0x41.val,s0x42.val,s0x43.val,s0x44.val,s0x45.val,s0x46.val,s0x47.val,s0x48.val,s0x49.val,s0x50.val,s0x51.val,s0x52.val,s0x53.val,s0x54.val,s0x55.val,s0x56.val,s0x57.val,s0x58.val,s0x59.val,s0x60.val,s0x61.val,s0x62.val,s0x63.val,s0x64.val,s0x65.val,s0x66.val,s0x67.val,s0x68.val,s0x69.val,s0x70.val,s0x71.val,s0x72.val,s0x73.val,s0x74.val,s0x75.val,s0x76.val,s0x77.val,s0x78.val,s0x79.val,s0x80.val,s0x81.val,s0x82.val,s0x83.val,s0x84.val,s0x85.val,s0x86.val,s0x87.val,s0x88.val,s0x89.val,s0x90.val,s0x91.val,s0x92.val,s0x93.val,s0x94.val,s0x95.val,s0x96.val,s0x97.val,s0x98.val,s0x99.val,s0x100.val,s0x101.val,s0x102.val,s0x103.val,s0x104.val,s0x105.val,s0x106.val,s0x107.val,s0x108.val,s0x109.val,s0x110.val,s0x111.val,s0x112.val,s0x113.val,s0x114.val,s0x115.val,s0x116.val,s0x117.val,s0x118.val,s0x119.val,s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=40) marketProof0 (by decide) s0x40.eq)
    (shelves_add (stored_shelf (i:=41) marketProof0 (by decide) s0x41.eq)
    (shelves_add (stored_shelf (i:=42) marketProof0 (by decide) s0x42.eq)
    (shelves_add (stored_shelf (i:=43) marketProof0 (by decide) s0x43.eq)
    (shelves_add (stored_shelf (i:=44) marketProof0 (by decide) s0x44.eq)
    (shelves_add (stored_shelf (i:=45) marketProof0 (by decide) s0x45.eq)
    (shelves_add (stored_shelf (i:=46) marketProof0 (by decide) s0x46.eq)
    (shelves_add (stored_shelf (i:=47) marketProof0 (by decide) s0x47.eq)
    (shelves_add (stored_shelf (i:=48) marketProof0 (by decide) s0x48.eq)
    (shelves_add (stored_shelf (i:=49) marketProof0 (by decide) s0x49.eq)
    (shelves_add (stored_shelf (i:=50) marketProof0 (by decide) s0x50.eq)
    (shelves_add (stored_shelf (i:=51) marketProof0 (by decide) s0x51.eq)
    (shelves_add (stored_shelf (i:=52) marketProof0 (by decide) s0x52.eq)
    (shelves_add (stored_shelf (i:=53) marketProof0 (by decide) s0x53.eq)
    (shelves_add (stored_shelf (i:=54) marketProof0 (by decide) s0x54.eq)
    (shelves_add (stored_shelf (i:=55) marketProof0 (by decide) s0x55.eq)
    (shelves_add (stored_shelf (i:=56) marketProof0 (by decide) s0x56.eq)
    (shelves_add (stored_shelf (i:=57) marketProof0 (by decide) s0x57.eq)
    (shelves_add (stored_shelf (i:=58) marketProof0 (by decide) s0x58.eq)
    (shelves_add (stored_shelf (i:=59) marketProof0 (by decide) s0x59.eq)
    shelfProof0Row60))))))))))))))))))))

theorem shelfProof0Row20 : shelves 0 20 [s0x20.val,s0x21.val,s0x22.val,s0x23.val,s0x24.val,s0x25.val,s0x26.val,s0x27.val,s0x28.val,s0x29.val,s0x30.val,s0x31.val,s0x32.val,s0x33.val,s0x34.val,s0x35.val,s0x36.val,s0x37.val,s0x38.val,s0x39.val,s0x40.val,s0x41.val,s0x42.val,s0x43.val,s0x44.val,s0x45.val,s0x46.val,s0x47.val,s0x48.val,s0x49.val,s0x50.val,s0x51.val,s0x52.val,s0x53.val,s0x54.val,s0x55.val,s0x56.val,s0x57.val,s0x58.val,s0x59.val,s0x60.val,s0x61.val,s0x62.val,s0x63.val,s0x64.val,s0x65.val,s0x66.val,s0x67.val,s0x68.val,s0x69.val,s0x70.val,s0x71.val,s0x72.val,s0x73.val,s0x74.val,s0x75.val,s0x76.val,s0x77.val,s0x78.val,s0x79.val,s0x80.val,s0x81.val,s0x82.val,s0x83.val,s0x84.val,s0x85.val,s0x86.val,s0x87.val,s0x88.val,s0x89.val,s0x90.val,s0x91.val,s0x92.val,s0x93.val,s0x94.val,s0x95.val,s0x96.val,s0x97.val,s0x98.val,s0x99.val,s0x100.val,s0x101.val,s0x102.val,s0x103.val,s0x104.val,s0x105.val,s0x106.val,s0x107.val,s0x108.val,s0x109.val,s0x110.val,s0x111.val,s0x112.val,s0x113.val,s0x114.val,s0x115.val,s0x116.val,s0x117.val,s0x118.val,s0x119.val,s0x120.val,s0x121.val,s0x122.val,s0x123.val,s0x124.val,s0x125.val,s0x126.val,s0x127.val,s0x128.val,s0x129.val,s0x130.val,s0x131.val,s0x132.val,s0x133.val,s0x134.val,s0x135.val,s0x136.val,s0x137.val,s0x138.val,s0x139.val,s0x140.val,s0x141.val,s0x142.val,s0x143.val,s0x144.val,s0x145.val,s0x146.val,s0x147.val,s0x148.val,s0x149.val,s0x150.val,s0x151.val,s0x152.val,s0x153.val,s0x154.val,s0x155.val,s0x156.val,s0x157.val,s0x158.val,s0x159.val,s0x160.val,s0x161.val,s0x162.val,s0x163.val,s0x164.val,s0x165.val,s0x166.val,s0x167.val,s0x168.val,s0x169.val,s0x170.val,s0x171.val,s0x172.val,s0x173.val,s0x174.val,s0x175.val,s0x176.val,s0x177.val,s0x178.val,s0x179.val,s0x180.val,s0x181.val,s0x182.val,s0x183.val,s0x184.val,s0x185.val,s0x186.val,s0x187.val,s0x188.val,s0x189.val,s0x190.val,s0x191.val,s0x192.val,s0x193.val,s0x194.val,s0x195.val,s0x196.val,s0x197.val,s0x198.val,s0x199.val,s0x200.val,s0x201.val,s0x202.val,s0x203.val,s0x204.val,s0x205.val,s0x206.val,s0x207.val,s0x208.val,s0x209.val,s0x210.val,s0x211.val,s0x212.val,s0x213.val,s0x214.val,s0x215.val,s0x216.val,s0x217.val,s0x218.val,s0x219.val,s0x220.val,s0x221.val,s0x222.val,s0x223.val,s0x224.val,s0x225.val,s0x226.val,s0x227.val,s0x228.val,s0x229.val,s0x230.val,s0x231.val,s0x232.val,s0x233.val,s0x234.val,s0x235.val,s0x236.val,s0x237.val,s0x238.val,s0x239.val,s0x240.val,s0x241.val,s0x242.val,s0x243.val,s0x244.val,s0x245.val,s0x246.val,s0x247.val,s0x248.val,s0x249.val,s0x250.val,s0x251.val,s0x252.val,s0x253.val,s0x254.val,s0x255.val,s0x256.val,s0x257.val,s0x258.val,s0x259.val] :=
  (shelves_add (stored_shelf (i:=20) marketProof0 (by decide) s0x20.eq)
    (shelves_add (stored_shelf (i:=21) marketProof0 (by decide) s0x21.eq)
    (shelves_add (stored_shelf (i:=22) marketProof0 (by decide) s0x22.eq)
    (shelves_add (stored_shelf (i:=23) marketProof0 (by decide) s0x23.eq)
    (shelves_add (stored_shelf (i:=24) marketProof0 (by decide) s0x24.eq)
    (shelves_add (stored_shelf (i:=25) marketProof0 (by decide) s0x25.eq)
    (shelves_add (stored_shelf (i:=26) marketProof0 (by decide) s0x26.eq)
    (shelves_add (stored_shelf (i:=27) marketProof0 (by decide) s0x27.eq)
    (shelves_add (stored_shelf (i:=28) marketProof0 (by decide) s0x28.eq)
    (shelves_add (stored_shelf (i:=29) marketProof0 (by decide) s0x29.eq)
    (shelves_add (stored_shelf (i:=30) marketProof0 (by decide) s0x30.eq)
    (shelves_add (stored_shelf (i:=31) marketProof0 (by decide) s0x31.eq)
    (shelves_add (stored_shelf (i:=32) marketProof0 (by decide) s0x32.eq)
    (shelves_add (stored_shelf (i:=33) marketProof0 (by decide) s0x33.eq)
    (shelves_add (stored_shelf (i:=34) marketProof0 (by decide) s0x34.eq)
    (shelves_add (stored_shelf (i:=35) marketProof0 (by decide) s0x35.eq)
    (shelves_add (stored_shelf (i:=36) marketProof0 (by decide) s0x36.eq)
    (shelves_add (stored_shelf (i:=37) marketProof0 (by decide) s0x37.eq)
    (shelves_add (stored_shelf (i:=38) marketProof0 (by decide) s0x38.eq)
    (shelves_add (stored_shelf (i:=39) marketProof0 (by decide) s0x39.eq)
    shelfProof0Row40))))))))))))))))))))

theorem shelfProof0 : shelves 0 0 shelves0 :=
  (shelves_add (stored_shelf (i:=0) marketProof0 (by decide) s0x0.eq)
    (shelves_add (stored_shelf (i:=1) marketProof0 (by decide) s0x1.eq)
    (shelves_add (stored_shelf (i:=2) marketProof0 (by decide) s0x2.eq)
    (shelves_add (stored_shelf (i:=3) marketProof0 (by decide) s0x3.eq)
    (shelves_add (stored_shelf (i:=4) marketProof0 (by decide) s0x4.eq)
    (shelves_add (stored_shelf (i:=5) marketProof0 (by decide) s0x5.eq)
    (shelves_add (stored_shelf (i:=6) marketProof0 (by decide) s0x6.eq)
    (shelves_add (stored_shelf (i:=7) marketProof0 (by decide) s0x7.eq)
    (shelves_add (stored_shelf (i:=8) marketProof0 (by decide) s0x8.eq)
    (shelves_add (stored_shelf (i:=9) marketProof0 (by decide) s0x9.eq)
    (shelves_add (stored_shelf (i:=10) marketProof0 (by decide) s0x10.eq)
    (shelves_add (stored_shelf (i:=11) marketProof0 (by decide) s0x11.eq)
    (shelves_add (stored_shelf (i:=12) marketProof0 (by decide) s0x12.eq)
    (shelves_add (stored_shelf (i:=13) marketProof0 (by decide) s0x13.eq)
    (shelves_add (stored_shelf (i:=14) marketProof0 (by decide) s0x14.eq)
    (shelves_add (stored_shelf (i:=15) marketProof0 (by decide) s0x15.eq)
    (shelves_add (stored_shelf (i:=16) marketProof0 (by decide) s0x16.eq)
    (shelves_add (stored_shelf (i:=17) marketProof0 (by decide) s0x17.eq)
    (shelves_add (stored_shelf (i:=18) marketProof0 (by decide) s0x18.eq)
    (shelves_add (stored_shelf (i:=19) marketProof0 (by decide) s0x19.eq)
    shelfProof0Row20))))))))))))))))))))

end OrderTriple.Witness
