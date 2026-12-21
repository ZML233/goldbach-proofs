import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Inv4
/-
SPDX-License-Identifier: Apache-2.0

Coverage certificates for inventory 4. The adjacent ranges meet exactly.
-/

namespace OrderTriple.Witness
open Packed

theorem stockProof4 : rangeStock 4 (firstKey 4) (lastKey 4) crops4 :=
  (stock_cons (stock_checked 4 35184372088832 36421322801152 _ 10 12 c4z0Base.eq c4z0.eq)
    (stock_cons (stock_checked 4 36421322801152 44942538539008 _ 10 12 c4z1Base.eq c4z1.eq)
    (stock_cons (stock_checked 4 44942538539008 54013508943872 _ 10 12 c4z2Base.eq c4z2.eq)
    (stock_cons (stock_checked 4 54013508943872 70368746045440 _ 10 12 c4z3Base.eq c4z3.eq)
    (stock_cons (stock_checked 4 70368746045440 79577155076096 _ 10 12 c4z4Base.eq c4z4.eq)
    (stock_cons (stock_checked 4 79577155076096 96894463246336 _ 10 12 c4z5Base.eq c4z5.eq)
    (stock_cons (stock_checked 4 96894463246336 114898965331968 _ 10 12 c4z6Base.eq c4z6.eq)
    (stock_cons (stock_checked 4 114898965331968 141837000081408 _ 10 12 c4z7Base.eq c4z7.eq)
    (stock_cons (stock_checked 4 141837000081408 193789327048704 _ 10 12 c4z8Base.eq c4z8.eq)
    (stock_single (stock_checked 4 193789327048704 501377302265856 _ 10 11 c4z9Base.eq c4z9.eq)))))))))))

theorem bankProof4Row15 : bank 4 15 [b4x15.val,b4x16.val,b4x17.val,b4x18.val,b4x19.val,b4x20.val,b4x21.val,b4x22.val,b4x23.val,b4x24.val,b4x25.val,b4x26.val,b4x27.val,b4x28.val] :=
  (bank_add (stored_bucket (d:=15) stockProof4 b4x15.eq)
    (bank_add (stored_bucket (d:=16) stockProof4 b4x16.eq)
    (bank_add (stored_bucket (d:=17) stockProof4 b4x17.eq)
    (bank_add (stored_bucket (d:=18) stockProof4 b4x18.eq)
    (bank_add (stored_bucket (d:=19) stockProof4 b4x19.eq)
    (bank_add (stored_bucket (d:=20) stockProof4 b4x20.eq)
    (bank_add (stored_bucket (d:=21) stockProof4 b4x21.eq)
    (bank_add (stored_bucket (d:=22) stockProof4 b4x22.eq)
    (bank_add (stored_bucket (d:=23) stockProof4 b4x23.eq)
    (bank_add (stored_bucket (d:=24) stockProof4 b4x24.eq)
    (bank_add (stored_bucket (d:=25) stockProof4 b4x25.eq)
    (bank_add (stored_bucket (d:=26) stockProof4 b4x26.eq)
    (bank_add (stored_bucket (d:=27) stockProof4 b4x27.eq)
    (bank_add (stored_bucket (d:=28) stockProof4 b4x28.eq)
    (bank_end (r:=4) (d:=29) (by decide))))))))))))))))

theorem bankProof4 : bank 4 0 bank4 :=
  (bank_add (stored_bucket (d:=0) stockProof4 b4x0.eq)
    (bank_add (stored_bucket (d:=1) stockProof4 b4x1.eq)
    (bank_add (stored_bucket (d:=2) stockProof4 b4x2.eq)
    (bank_add (stored_bucket (d:=3) stockProof4 b4x3.eq)
    (bank_add (stored_bucket (d:=4) stockProof4 b4x4.eq)
    (bank_add (stored_bucket (d:=5) stockProof4 b4x5.eq)
    (bank_add (stored_bucket (d:=6) stockProof4 b4x6.eq)
    (bank_add (stored_bucket (d:=7) stockProof4 b4x7.eq)
    (bank_add (stored_bucket (d:=8) stockProof4 b4x8.eq)
    (bank_add (stored_bucket (d:=9) stockProof4 b4x9.eq)
    (bank_add (stored_bucket (d:=10) stockProof4 b4x10.eq)
    (bank_add (stored_bucket (d:=11) stockProof4 b4x11.eq)
    (bank_add (stored_bucket (d:=12) stockProof4 b4x12.eq)
    (bank_add (stored_bucket (d:=13) stockProof4 b4x13.eq)
    (bank_add (stored_bucket (d:=14) stockProof4 b4x14.eq)
    bankProof4Row15)))))))))))))))

theorem rowProof4x0 : rowGroup 4 0 0 di4a0 :=
  (group_add (panels_sound (f:=0) bankProof4 0 2 _ 0 p4x0y0Base.eq p4x0y0.eq)
    (group_end (f:=0) (j:=2) (by decide) 4))

theorem rowProof4x1 : rowGroup 4 1 0 di4a1 :=
  (group_add (panels_sound (f:=1) bankProof4 0 4 _ 0 p4x1y0Base.eq p4x1y0.eq)
    (group_end (f:=1) (j:=4) (by decide) 4))

theorem rowProof4x2 : rowGroup 4 2 0 di4a2 :=
  (group_add (panels_sound (f:=2) bankProof4 0 6 _ 0 p4x2y0Base.eq p4x2y0.eq)
    (group_end (f:=2) (j:=6) (by decide) 4))

theorem rowProof4x3 : rowGroup 4 3 0 di4a3 :=
  (group_add (panels_sound (f:=3) bankProof4 0 8 _ 0 p4x3y0Base.eq p4x3y0.eq)
    (group_end (f:=3) (j:=8) (by decide) 4))

theorem rowProof4x4 : rowGroup 4 4 0 di4a4 :=
  (group_add (panels_sound (f:=4) bankProof4 0 10 _ 2 p4x4y0Base.eq p4x4y0.eq)
    (group_end (f:=4) (j:=10) (by decide) 4))

theorem rowProof4x5 : rowGroup 4 5 0 di4a5 :=
  (group_add (panels_sound (f:=5) bankProof4 0 12 _ 3 p4x5y0Base.eq p4x5y0.eq)
    (group_end (f:=5) (j:=12) (by decide) 4))

theorem rowProof4x6 : rowGroup 4 6 0 di4a6 :=
  (group_add (panels_sound (f:=6) bankProof4 0 14 _ 4 p4x6y0Base.eq p4x6y0.eq)
    (group_end (f:=6) (j:=14) (by decide) 4))

theorem rowProof4x7 : rowGroup 4 7 0 di4a7 :=
  (group_add (panels_sound (f:=7) bankProof4 0 16 _ 4 p4x7y0Base.eq p4x7y0.eq)
    (group_end (f:=7) (j:=16) (by decide) 4))

theorem rowProof4x8 : rowGroup 4 8 0 di4a8 :=
  (group_add (panels_sound (f:=8) bankProof4 0 18 _ 5 p4x8y0Base.eq p4x8y0.eq)
    (group_end (f:=8) (j:=18) (by decide) 4))

theorem rowProof4x9 : rowGroup 4 9 0 di4a9 :=
  (group_add (panels_sound (f:=9) bankProof4 0 20 _ 6 p4x9y0Base.eq p4x9y0.eq)
    (group_end (f:=9) (j:=20) (by decide) 4))

theorem rowProof4x10 : rowGroup 4 10 0 di4a10 :=
  (group_add (panels_sound (f:=10) bankProof4 0 22 _ 6 p4x10y0Base.eq p4x10y0.eq)
    (group_end (f:=10) (j:=22) (by decide) 4))

theorem rowProof4x11 : rowGroup 4 11 0 di4a11 :=
  (group_add (panels_sound (f:=11) bankProof4 0 24 _ 7 p4x11y0Base.eq p4x11y0.eq)
    (group_end (f:=11) (j:=24) (by decide) 4))

theorem rowProof4x12 : rowGroup 4 12 0 di4a12 :=
  (group_add (panels_sound (f:=12) bankProof4 0 26 _ 8 p4x12y0Base.eq p4x12y0.eq)
    (group_end (f:=12) (j:=26) (by decide) 4))

theorem rowProof4x13 : rowGroup 4 13 0 di4a13 :=
  (group_add (panels_sound (f:=13) bankProof4 0 28 _ 8 p4x13y0Base.eq p4x13y0.eq)
    (group_end (f:=13) (j:=28) (by decide) 4))

theorem rowProof4x14 : rowGroup 4 14 0 di4a14 :=
  (group_add (panels_sound (f:=14) bankProof4 0 30 _ 9 p4x14y0Base.eq p4x14y0.eq)
    (group_end (f:=14) (j:=30) (by decide) 4))

theorem rowProof4x15 : rowGroup 4 15 0 di4a15 :=
  (group_add (panels_sound (f:=15) bankProof4 0 32 _ 9 p4x15y0Base.eq p4x15y0.eq)
    (group_end (f:=15) (j:=32) (by decide) 4))

theorem rowProof4x16 : rowGroup 4 16 0 di4a16 :=
  (group_add (panels_sound (f:=16) bankProof4 0 34 _ 10 p4x16y0Base.eq p4x16y0.eq)
    (group_end (f:=16) (j:=34) (by decide) 4))

theorem rowProof4x17 : rowGroup 4 17 0 di4a17 :=
  (group_add (panels_sound (f:=17) bankProof4 0 36 _ 10 p4x17y0Base.eq p4x17y0.eq)
    (group_end (f:=17) (j:=36) (by decide) 4))

theorem rowProof4x18 : rowGroup 4 18 0 di4a18 :=
  (group_add (panels_sound (f:=18) bankProof4 0 38 _ 11 p4x18y0Base.eq p4x18y0.eq)
    (group_end (f:=18) (j:=38) (by decide) 4))

theorem rowProof4x19 : rowGroup 4 19 0 di4a19 :=
  (group_add (panels_sound (f:=19) bankProof4 0 40 _ 11 p4x19y0Base.eq p4x19y0.eq)
    (group_end (f:=19) (j:=40) (by decide) 4))

theorem rowProof4x20 : rowGroup 4 20 0 di4a20 :=
  (group_add (panels_sound (f:=20) bankProof4 0 42 _ 12 p4x20y0Base.eq p4x20y0.eq)
    (group_end (f:=20) (j:=42) (by decide) 4))

theorem rowProof4x21 : rowGroup 4 21 0 di4a21 :=
  (group_add (panels_sound (f:=21) bankProof4 0 44 _ 13 p4x21y0Base.eq p4x21y0.eq)
    (group_end (f:=21) (j:=44) (by decide) 4))

theorem rowProof4x22 : rowGroup 4 22 0 di4a22 :=
  (group_add (panels_sound (f:=22) bankProof4 0 46 _ 13 p4x22y0Base.eq p4x22y0.eq)
    (group_end (f:=22) (j:=46) (by decide) 4))

theorem rowProof4x23 : rowGroup 4 23 0 di4a23 :=
  (group_add (panels_sound (f:=23) bankProof4 0 48 _ 14 p4x23y0Base.eq p4x23y0.eq)
    (group_end (f:=23) (j:=48) (by decide) 4))

theorem rowProof4x24 : rowGroup 4 24 0 di4a24 :=
  (group_add (panels_sound (f:=24) bankProof4 0 50 _ 14 p4x24y0Base.eq p4x24y0.eq)
    (group_end (f:=24) (j:=50) (by decide) 4))

theorem rowProof4x25 : rowGroup 4 25 0 di4a25 :=
  (group_add (panels_sound (f:=25) bankProof4 0 50 _ 14 p4x25y0Base.eq p4x25y0.eq)
    (group_add (panels_sound (f:=25) bankProof4 50 2 _ 12 p4x25y50Base.eq p4x25y50.eq)
    (group_end (f:=25) (j:=52) (by decide) 4)))

theorem rowProof4x26 : rowGroup 4 26 0 di4a26 :=
  (group_add (panels_sound (f:=26) bankProof4 0 32 _ 14 p4x26y0Base.eq p4x26y0.eq)
    (group_add (panels_sound (f:=26) bankProof4 32 22 _ 14 p4x26y32Base.eq p4x26y32.eq)
    (group_end (f:=26) (j:=54) (by decide) 4)))

theorem rowProof4x27 : rowGroup 4 27 0 di4a27 :=
  (group_add (panels_sound (f:=27) bankProof4 0 23 _ 14 p4x27y0Base.eq p4x27y0.eq)
    (group_add (panels_sound (f:=27) bankProof4 23 24 _ 14 p4x27y23Base.eq p4x27y23.eq)
    (group_add (panels_sound (f:=27) bankProof4 47 9 _ 13 p4x27y47Base.eq p4x27y47.eq)
    (group_end (f:=27) (j:=56) (by decide) 4))))

theorem rowProof4x28 : rowGroup 4 28 0 di4a28 :=
  (group_add (panels_sound (f:=28) bankProof4 0 18 _ 14 p4x28y0Base.eq p4x28y0.eq)
    (group_add (panels_sound (f:=28) bankProof4 18 14 _ 14 p4x28y18Base.eq p4x28y18.eq)
    (group_add (panels_sound (f:=28) bankProof4 32 24 _ 14 p4x28y32Base.eq p4x28y32.eq)
    (group_add (panels_sound (f:=28) bankProof4 56 2 _ 12 p4x28y56Base.eq p4x28y56.eq)
    (group_end (f:=28) (j:=58) (by decide) 4)))))

theorem marketProof4Row15 : sweepBank 4 15 [di4a15,di4a16,di4a17,di4a18,di4a19,di4a20,di4a21,di4a22,di4a23,di4a24,di4a25,di4a26,di4a27,di4a28] :=
  (sweep_add rowProof4x15
    (sweep_add rowProof4x16
    (sweep_add rowProof4x17
    (sweep_add rowProof4x18
    (sweep_add rowProof4x19
    (sweep_add rowProof4x20
    (sweep_add rowProof4x21
    (sweep_add rowProof4x22
    (sweep_add rowProof4x23
    (sweep_add rowProof4x24
    (sweep_add rowProof4x25
    (sweep_add rowProof4x26
    (sweep_add rowProof4x27
    (sweep_add rowProof4x28
    (sweep_end (r:=4) (f:=29) (by decide))))))))))))))))

theorem marketProof4 : sweepBank 4 0 library4 :=
  (sweep_add rowProof4x0
    (sweep_add rowProof4x1
    (sweep_add rowProof4x2
    (sweep_add rowProof4x3
    (sweep_add rowProof4x4
    (sweep_add rowProof4x5
    (sweep_add rowProof4x6
    (sweep_add rowProof4x7
    (sweep_add rowProof4x8
    (sweep_add rowProof4x9
    (sweep_add rowProof4x10
    (sweep_add rowProof4x11
    (sweep_add rowProof4x12
    (sweep_add rowProof4x13
    (sweep_add rowProof4x14
    marketProof4Row15)))))))))))))))

theorem shelfProof4Row220 : shelves 4 220 [s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=220) marketProof4 (by decide) s4x220.eq)
    (shelves_add (stored_shelf (i:=221) marketProof4 (by decide) s4x221.eq)
    (shelves_add (stored_shelf (i:=222) marketProof4 (by decide) s4x222.eq)
    (shelves_add (stored_shelf (i:=223) marketProof4 (by decide) s4x223.eq)
    (shelves_add (stored_shelf (i:=224) marketProof4 (by decide) s4x224.eq)
    (shelves_add (stored_shelf (i:=225) marketProof4 (by decide) s4x225.eq)
    (shelves_add (stored_shelf (i:=226) marketProof4 (by decide) s4x226.eq)
    (shelves_add (stored_shelf (i:=227) marketProof4 (by decide) s4x227.eq)
    (shelves_end (r:=4) (j:=228) (by decide))))))))))

theorem shelfProof4Row200 : shelves 4 200 [s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=200) marketProof4 (by decide) s4x200.eq)
    (shelves_add (stored_shelf (i:=201) marketProof4 (by decide) s4x201.eq)
    (shelves_add (stored_shelf (i:=202) marketProof4 (by decide) s4x202.eq)
    (shelves_add (stored_shelf (i:=203) marketProof4 (by decide) s4x203.eq)
    (shelves_add (stored_shelf (i:=204) marketProof4 (by decide) s4x204.eq)
    (shelves_add (stored_shelf (i:=205) marketProof4 (by decide) s4x205.eq)
    (shelves_add (stored_shelf (i:=206) marketProof4 (by decide) s4x206.eq)
    (shelves_add (stored_shelf (i:=207) marketProof4 (by decide) s4x207.eq)
    (shelves_add (stored_shelf (i:=208) marketProof4 (by decide) s4x208.eq)
    (shelves_add (stored_shelf (i:=209) marketProof4 (by decide) s4x209.eq)
    (shelves_add (stored_shelf (i:=210) marketProof4 (by decide) s4x210.eq)
    (shelves_add (stored_shelf (i:=211) marketProof4 (by decide) s4x211.eq)
    (shelves_add (stored_shelf (i:=212) marketProof4 (by decide) s4x212.eq)
    (shelves_add (stored_shelf (i:=213) marketProof4 (by decide) s4x213.eq)
    (shelves_add (stored_shelf (i:=214) marketProof4 (by decide) s4x214.eq)
    (shelves_add (stored_shelf (i:=215) marketProof4 (by decide) s4x215.eq)
    (shelves_add (stored_shelf (i:=216) marketProof4 (by decide) s4x216.eq)
    (shelves_add (stored_shelf (i:=217) marketProof4 (by decide) s4x217.eq)
    (shelves_add (stored_shelf (i:=218) marketProof4 (by decide) s4x218.eq)
    (shelves_add (stored_shelf (i:=219) marketProof4 (by decide) s4x219.eq)
    shelfProof4Row220))))))))))))))))))))

theorem shelfProof4Row180 : shelves 4 180 [s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=180) marketProof4 (by decide) s4x180.eq)
    (shelves_add (stored_shelf (i:=181) marketProof4 (by decide) s4x181.eq)
    (shelves_add (stored_shelf (i:=182) marketProof4 (by decide) s4x182.eq)
    (shelves_add (stored_shelf (i:=183) marketProof4 (by decide) s4x183.eq)
    (shelves_add (stored_shelf (i:=184) marketProof4 (by decide) s4x184.eq)
    (shelves_add (stored_shelf (i:=185) marketProof4 (by decide) s4x185.eq)
    (shelves_add (stored_shelf (i:=186) marketProof4 (by decide) s4x186.eq)
    (shelves_add (stored_shelf (i:=187) marketProof4 (by decide) s4x187.eq)
    (shelves_add (stored_shelf (i:=188) marketProof4 (by decide) s4x188.eq)
    (shelves_add (stored_shelf (i:=189) marketProof4 (by decide) s4x189.eq)
    (shelves_add (stored_shelf (i:=190) marketProof4 (by decide) s4x190.eq)
    (shelves_add (stored_shelf (i:=191) marketProof4 (by decide) s4x191.eq)
    (shelves_add (stored_shelf (i:=192) marketProof4 (by decide) s4x192.eq)
    (shelves_add (stored_shelf (i:=193) marketProof4 (by decide) s4x193.eq)
    (shelves_add (stored_shelf (i:=194) marketProof4 (by decide) s4x194.eq)
    (shelves_add (stored_shelf (i:=195) marketProof4 (by decide) s4x195.eq)
    (shelves_add (stored_shelf (i:=196) marketProof4 (by decide) s4x196.eq)
    (shelves_add (stored_shelf (i:=197) marketProof4 (by decide) s4x197.eq)
    (shelves_add (stored_shelf (i:=198) marketProof4 (by decide) s4x198.eq)
    (shelves_add (stored_shelf (i:=199) marketProof4 (by decide) s4x199.eq)
    shelfProof4Row200))))))))))))))))))))

theorem shelfProof4Row160 : shelves 4 160 [s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=160) marketProof4 (by decide) s4x160.eq)
    (shelves_add (stored_shelf (i:=161) marketProof4 (by decide) s4x161.eq)
    (shelves_add (stored_shelf (i:=162) marketProof4 (by decide) s4x162.eq)
    (shelves_add (stored_shelf (i:=163) marketProof4 (by decide) s4x163.eq)
    (shelves_add (stored_shelf (i:=164) marketProof4 (by decide) s4x164.eq)
    (shelves_add (stored_shelf (i:=165) marketProof4 (by decide) s4x165.eq)
    (shelves_add (stored_shelf (i:=166) marketProof4 (by decide) s4x166.eq)
    (shelves_add (stored_shelf (i:=167) marketProof4 (by decide) s4x167.eq)
    (shelves_add (stored_shelf (i:=168) marketProof4 (by decide) s4x168.eq)
    (shelves_add (stored_shelf (i:=169) marketProof4 (by decide) s4x169.eq)
    (shelves_add (stored_shelf (i:=170) marketProof4 (by decide) s4x170.eq)
    (shelves_add (stored_shelf (i:=171) marketProof4 (by decide) s4x171.eq)
    (shelves_add (stored_shelf (i:=172) marketProof4 (by decide) s4x172.eq)
    (shelves_add (stored_shelf (i:=173) marketProof4 (by decide) s4x173.eq)
    (shelves_add (stored_shelf (i:=174) marketProof4 (by decide) s4x174.eq)
    (shelves_add (stored_shelf (i:=175) marketProof4 (by decide) s4x175.eq)
    (shelves_add (stored_shelf (i:=176) marketProof4 (by decide) s4x176.eq)
    (shelves_add (stored_shelf (i:=177) marketProof4 (by decide) s4x177.eq)
    (shelves_add (stored_shelf (i:=178) marketProof4 (by decide) s4x178.eq)
    (shelves_add (stored_shelf (i:=179) marketProof4 (by decide) s4x179.eq)
    shelfProof4Row180))))))))))))))))))))

theorem shelfProof4Row140 : shelves 4 140 [s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=140) marketProof4 (by decide) s4x140.eq)
    (shelves_add (stored_shelf (i:=141) marketProof4 (by decide) s4x141.eq)
    (shelves_add (stored_shelf (i:=142) marketProof4 (by decide) s4x142.eq)
    (shelves_add (stored_shelf (i:=143) marketProof4 (by decide) s4x143.eq)
    (shelves_add (stored_shelf (i:=144) marketProof4 (by decide) s4x144.eq)
    (shelves_add (stored_shelf (i:=145) marketProof4 (by decide) s4x145.eq)
    (shelves_add (stored_shelf (i:=146) marketProof4 (by decide) s4x146.eq)
    (shelves_add (stored_shelf (i:=147) marketProof4 (by decide) s4x147.eq)
    (shelves_add (stored_shelf (i:=148) marketProof4 (by decide) s4x148.eq)
    (shelves_add (stored_shelf (i:=149) marketProof4 (by decide) s4x149.eq)
    (shelves_add (stored_shelf (i:=150) marketProof4 (by decide) s4x150.eq)
    (shelves_add (stored_shelf (i:=151) marketProof4 (by decide) s4x151.eq)
    (shelves_add (stored_shelf (i:=152) marketProof4 (by decide) s4x152.eq)
    (shelves_add (stored_shelf (i:=153) marketProof4 (by decide) s4x153.eq)
    (shelves_add (stored_shelf (i:=154) marketProof4 (by decide) s4x154.eq)
    (shelves_add (stored_shelf (i:=155) marketProof4 (by decide) s4x155.eq)
    (shelves_add (stored_shelf (i:=156) marketProof4 (by decide) s4x156.eq)
    (shelves_add (stored_shelf (i:=157) marketProof4 (by decide) s4x157.eq)
    (shelves_add (stored_shelf (i:=158) marketProof4 (by decide) s4x158.eq)
    (shelves_add (stored_shelf (i:=159) marketProof4 (by decide) s4x159.eq)
    shelfProof4Row160))))))))))))))))))))

theorem shelfProof4Row120 : shelves 4 120 [s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=120) marketProof4 (by decide) s4x120.eq)
    (shelves_add (stored_shelf (i:=121) marketProof4 (by decide) s4x121.eq)
    (shelves_add (stored_shelf (i:=122) marketProof4 (by decide) s4x122.eq)
    (shelves_add (stored_shelf (i:=123) marketProof4 (by decide) s4x123.eq)
    (shelves_add (stored_shelf (i:=124) marketProof4 (by decide) s4x124.eq)
    (shelves_add (stored_shelf (i:=125) marketProof4 (by decide) s4x125.eq)
    (shelves_add (stored_shelf (i:=126) marketProof4 (by decide) s4x126.eq)
    (shelves_add (stored_shelf (i:=127) marketProof4 (by decide) s4x127.eq)
    (shelves_add (stored_shelf (i:=128) marketProof4 (by decide) s4x128.eq)
    (shelves_add (stored_shelf (i:=129) marketProof4 (by decide) s4x129.eq)
    (shelves_add (stored_shelf (i:=130) marketProof4 (by decide) s4x130.eq)
    (shelves_add (stored_shelf (i:=131) marketProof4 (by decide) s4x131.eq)
    (shelves_add (stored_shelf (i:=132) marketProof4 (by decide) s4x132.eq)
    (shelves_add (stored_shelf (i:=133) marketProof4 (by decide) s4x133.eq)
    (shelves_add (stored_shelf (i:=134) marketProof4 (by decide) s4x134.eq)
    (shelves_add (stored_shelf (i:=135) marketProof4 (by decide) s4x135.eq)
    (shelves_add (stored_shelf (i:=136) marketProof4 (by decide) s4x136.eq)
    (shelves_add (stored_shelf (i:=137) marketProof4 (by decide) s4x137.eq)
    (shelves_add (stored_shelf (i:=138) marketProof4 (by decide) s4x138.eq)
    (shelves_add (stored_shelf (i:=139) marketProof4 (by decide) s4x139.eq)
    shelfProof4Row140))))))))))))))))))))

theorem shelfProof4Row100 : shelves 4 100 [s4x100.val,s4x101.val,s4x102.val,s4x103.val,s4x104.val,s4x105.val,s4x106.val,s4x107.val,s4x108.val,s4x109.val,s4x110.val,s4x111.val,s4x112.val,s4x113.val,s4x114.val,s4x115.val,s4x116.val,s4x117.val,s4x118.val,s4x119.val,s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=100) marketProof4 (by decide) s4x100.eq)
    (shelves_add (stored_shelf (i:=101) marketProof4 (by decide) s4x101.eq)
    (shelves_add (stored_shelf (i:=102) marketProof4 (by decide) s4x102.eq)
    (shelves_add (stored_shelf (i:=103) marketProof4 (by decide) s4x103.eq)
    (shelves_add (stored_shelf (i:=104) marketProof4 (by decide) s4x104.eq)
    (shelves_add (stored_shelf (i:=105) marketProof4 (by decide) s4x105.eq)
    (shelves_add (stored_shelf (i:=106) marketProof4 (by decide) s4x106.eq)
    (shelves_add (stored_shelf (i:=107) marketProof4 (by decide) s4x107.eq)
    (shelves_add (stored_shelf (i:=108) marketProof4 (by decide) s4x108.eq)
    (shelves_add (stored_shelf (i:=109) marketProof4 (by decide) s4x109.eq)
    (shelves_add (stored_shelf (i:=110) marketProof4 (by decide) s4x110.eq)
    (shelves_add (stored_shelf (i:=111) marketProof4 (by decide) s4x111.eq)
    (shelves_add (stored_shelf (i:=112) marketProof4 (by decide) s4x112.eq)
    (shelves_add (stored_shelf (i:=113) marketProof4 (by decide) s4x113.eq)
    (shelves_add (stored_shelf (i:=114) marketProof4 (by decide) s4x114.eq)
    (shelves_add (stored_shelf (i:=115) marketProof4 (by decide) s4x115.eq)
    (shelves_add (stored_shelf (i:=116) marketProof4 (by decide) s4x116.eq)
    (shelves_add (stored_shelf (i:=117) marketProof4 (by decide) s4x117.eq)
    (shelves_add (stored_shelf (i:=118) marketProof4 (by decide) s4x118.eq)
    (shelves_add (stored_shelf (i:=119) marketProof4 (by decide) s4x119.eq)
    shelfProof4Row120))))))))))))))))))))

theorem shelfProof4Row80 : shelves 4 80 [s4x80.val,s4x81.val,s4x82.val,s4x83.val,s4x84.val,s4x85.val,s4x86.val,s4x87.val,s4x88.val,s4x89.val,s4x90.val,s4x91.val,s4x92.val,s4x93.val,s4x94.val,s4x95.val,s4x96.val,s4x97.val,s4x98.val,s4x99.val,s4x100.val,s4x101.val,s4x102.val,s4x103.val,s4x104.val,s4x105.val,s4x106.val,s4x107.val,s4x108.val,s4x109.val,s4x110.val,s4x111.val,s4x112.val,s4x113.val,s4x114.val,s4x115.val,s4x116.val,s4x117.val,s4x118.val,s4x119.val,s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=80) marketProof4 (by decide) s4x80.eq)
    (shelves_add (stored_shelf (i:=81) marketProof4 (by decide) s4x81.eq)
    (shelves_add (stored_shelf (i:=82) marketProof4 (by decide) s4x82.eq)
    (shelves_add (stored_shelf (i:=83) marketProof4 (by decide) s4x83.eq)
    (shelves_add (stored_shelf (i:=84) marketProof4 (by decide) s4x84.eq)
    (shelves_add (stored_shelf (i:=85) marketProof4 (by decide) s4x85.eq)
    (shelves_add (stored_shelf (i:=86) marketProof4 (by decide) s4x86.eq)
    (shelves_add (stored_shelf (i:=87) marketProof4 (by decide) s4x87.eq)
    (shelves_add (stored_shelf (i:=88) marketProof4 (by decide) s4x88.eq)
    (shelves_add (stored_shelf (i:=89) marketProof4 (by decide) s4x89.eq)
    (shelves_add (stored_shelf (i:=90) marketProof4 (by decide) s4x90.eq)
    (shelves_add (stored_shelf (i:=91) marketProof4 (by decide) s4x91.eq)
    (shelves_add (stored_shelf (i:=92) marketProof4 (by decide) s4x92.eq)
    (shelves_add (stored_shelf (i:=93) marketProof4 (by decide) s4x93.eq)
    (shelves_add (stored_shelf (i:=94) marketProof4 (by decide) s4x94.eq)
    (shelves_add (stored_shelf (i:=95) marketProof4 (by decide) s4x95.eq)
    (shelves_add (stored_shelf (i:=96) marketProof4 (by decide) s4x96.eq)
    (shelves_add (stored_shelf (i:=97) marketProof4 (by decide) s4x97.eq)
    (shelves_add (stored_shelf (i:=98) marketProof4 (by decide) s4x98.eq)
    (shelves_add (stored_shelf (i:=99) marketProof4 (by decide) s4x99.eq)
    shelfProof4Row100))))))))))))))))))))

theorem shelfProof4Row60 : shelves 4 60 [s4x60.val,s4x61.val,s4x62.val,s4x63.val,s4x64.val,s4x65.val,s4x66.val,s4x67.val,s4x68.val,s4x69.val,s4x70.val,s4x71.val,s4x72.val,s4x73.val,s4x74.val,s4x75.val,s4x76.val,s4x77.val,s4x78.val,s4x79.val,s4x80.val,s4x81.val,s4x82.val,s4x83.val,s4x84.val,s4x85.val,s4x86.val,s4x87.val,s4x88.val,s4x89.val,s4x90.val,s4x91.val,s4x92.val,s4x93.val,s4x94.val,s4x95.val,s4x96.val,s4x97.val,s4x98.val,s4x99.val,s4x100.val,s4x101.val,s4x102.val,s4x103.val,s4x104.val,s4x105.val,s4x106.val,s4x107.val,s4x108.val,s4x109.val,s4x110.val,s4x111.val,s4x112.val,s4x113.val,s4x114.val,s4x115.val,s4x116.val,s4x117.val,s4x118.val,s4x119.val,s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=60) marketProof4 (by decide) s4x60.eq)
    (shelves_add (stored_shelf (i:=61) marketProof4 (by decide) s4x61.eq)
    (shelves_add (stored_shelf (i:=62) marketProof4 (by decide) s4x62.eq)
    (shelves_add (stored_shelf (i:=63) marketProof4 (by decide) s4x63.eq)
    (shelves_add (stored_shelf (i:=64) marketProof4 (by decide) s4x64.eq)
    (shelves_add (stored_shelf (i:=65) marketProof4 (by decide) s4x65.eq)
    (shelves_add (stored_shelf (i:=66) marketProof4 (by decide) s4x66.eq)
    (shelves_add (stored_shelf (i:=67) marketProof4 (by decide) s4x67.eq)
    (shelves_add (stored_shelf (i:=68) marketProof4 (by decide) s4x68.eq)
    (shelves_add (stored_shelf (i:=69) marketProof4 (by decide) s4x69.eq)
    (shelves_add (stored_shelf (i:=70) marketProof4 (by decide) s4x70.eq)
    (shelves_add (stored_shelf (i:=71) marketProof4 (by decide) s4x71.eq)
    (shelves_add (stored_shelf (i:=72) marketProof4 (by decide) s4x72.eq)
    (shelves_add (stored_shelf (i:=73) marketProof4 (by decide) s4x73.eq)
    (shelves_add (stored_shelf (i:=74) marketProof4 (by decide) s4x74.eq)
    (shelves_add (stored_shelf (i:=75) marketProof4 (by decide) s4x75.eq)
    (shelves_add (stored_shelf (i:=76) marketProof4 (by decide) s4x76.eq)
    (shelves_add (stored_shelf (i:=77) marketProof4 (by decide) s4x77.eq)
    (shelves_add (stored_shelf (i:=78) marketProof4 (by decide) s4x78.eq)
    (shelves_add (stored_shelf (i:=79) marketProof4 (by decide) s4x79.eq)
    shelfProof4Row80))))))))))))))))))))

theorem shelfProof4Row40 : shelves 4 40 [s4x40.val,s4x41.val,s4x42.val,s4x43.val,s4x44.val,s4x45.val,s4x46.val,s4x47.val,s4x48.val,s4x49.val,s4x50.val,s4x51.val,s4x52.val,s4x53.val,s4x54.val,s4x55.val,s4x56.val,s4x57.val,s4x58.val,s4x59.val,s4x60.val,s4x61.val,s4x62.val,s4x63.val,s4x64.val,s4x65.val,s4x66.val,s4x67.val,s4x68.val,s4x69.val,s4x70.val,s4x71.val,s4x72.val,s4x73.val,s4x74.val,s4x75.val,s4x76.val,s4x77.val,s4x78.val,s4x79.val,s4x80.val,s4x81.val,s4x82.val,s4x83.val,s4x84.val,s4x85.val,s4x86.val,s4x87.val,s4x88.val,s4x89.val,s4x90.val,s4x91.val,s4x92.val,s4x93.val,s4x94.val,s4x95.val,s4x96.val,s4x97.val,s4x98.val,s4x99.val,s4x100.val,s4x101.val,s4x102.val,s4x103.val,s4x104.val,s4x105.val,s4x106.val,s4x107.val,s4x108.val,s4x109.val,s4x110.val,s4x111.val,s4x112.val,s4x113.val,s4x114.val,s4x115.val,s4x116.val,s4x117.val,s4x118.val,s4x119.val,s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=40) marketProof4 (by decide) s4x40.eq)
    (shelves_add (stored_shelf (i:=41) marketProof4 (by decide) s4x41.eq)
    (shelves_add (stored_shelf (i:=42) marketProof4 (by decide) s4x42.eq)
    (shelves_add (stored_shelf (i:=43) marketProof4 (by decide) s4x43.eq)
    (shelves_add (stored_shelf (i:=44) marketProof4 (by decide) s4x44.eq)
    (shelves_add (stored_shelf (i:=45) marketProof4 (by decide) s4x45.eq)
    (shelves_add (stored_shelf (i:=46) marketProof4 (by decide) s4x46.eq)
    (shelves_add (stored_shelf (i:=47) marketProof4 (by decide) s4x47.eq)
    (shelves_add (stored_shelf (i:=48) marketProof4 (by decide) s4x48.eq)
    (shelves_add (stored_shelf (i:=49) marketProof4 (by decide) s4x49.eq)
    (shelves_add (stored_shelf (i:=50) marketProof4 (by decide) s4x50.eq)
    (shelves_add (stored_shelf (i:=51) marketProof4 (by decide) s4x51.eq)
    (shelves_add (stored_shelf (i:=52) marketProof4 (by decide) s4x52.eq)
    (shelves_add (stored_shelf (i:=53) marketProof4 (by decide) s4x53.eq)
    (shelves_add (stored_shelf (i:=54) marketProof4 (by decide) s4x54.eq)
    (shelves_add (stored_shelf (i:=55) marketProof4 (by decide) s4x55.eq)
    (shelves_add (stored_shelf (i:=56) marketProof4 (by decide) s4x56.eq)
    (shelves_add (stored_shelf (i:=57) marketProof4 (by decide) s4x57.eq)
    (shelves_add (stored_shelf (i:=58) marketProof4 (by decide) s4x58.eq)
    (shelves_add (stored_shelf (i:=59) marketProof4 (by decide) s4x59.eq)
    shelfProof4Row60))))))))))))))))))))

theorem shelfProof4Row20 : shelves 4 20 [s4x20.val,s4x21.val,s4x22.val,s4x23.val,s4x24.val,s4x25.val,s4x26.val,s4x27.val,s4x28.val,s4x29.val,s4x30.val,s4x31.val,s4x32.val,s4x33.val,s4x34.val,s4x35.val,s4x36.val,s4x37.val,s4x38.val,s4x39.val,s4x40.val,s4x41.val,s4x42.val,s4x43.val,s4x44.val,s4x45.val,s4x46.val,s4x47.val,s4x48.val,s4x49.val,s4x50.val,s4x51.val,s4x52.val,s4x53.val,s4x54.val,s4x55.val,s4x56.val,s4x57.val,s4x58.val,s4x59.val,s4x60.val,s4x61.val,s4x62.val,s4x63.val,s4x64.val,s4x65.val,s4x66.val,s4x67.val,s4x68.val,s4x69.val,s4x70.val,s4x71.val,s4x72.val,s4x73.val,s4x74.val,s4x75.val,s4x76.val,s4x77.val,s4x78.val,s4x79.val,s4x80.val,s4x81.val,s4x82.val,s4x83.val,s4x84.val,s4x85.val,s4x86.val,s4x87.val,s4x88.val,s4x89.val,s4x90.val,s4x91.val,s4x92.val,s4x93.val,s4x94.val,s4x95.val,s4x96.val,s4x97.val,s4x98.val,s4x99.val,s4x100.val,s4x101.val,s4x102.val,s4x103.val,s4x104.val,s4x105.val,s4x106.val,s4x107.val,s4x108.val,s4x109.val,s4x110.val,s4x111.val,s4x112.val,s4x113.val,s4x114.val,s4x115.val,s4x116.val,s4x117.val,s4x118.val,s4x119.val,s4x120.val,s4x121.val,s4x122.val,s4x123.val,s4x124.val,s4x125.val,s4x126.val,s4x127.val,s4x128.val,s4x129.val,s4x130.val,s4x131.val,s4x132.val,s4x133.val,s4x134.val,s4x135.val,s4x136.val,s4x137.val,s4x138.val,s4x139.val,s4x140.val,s4x141.val,s4x142.val,s4x143.val,s4x144.val,s4x145.val,s4x146.val,s4x147.val,s4x148.val,s4x149.val,s4x150.val,s4x151.val,s4x152.val,s4x153.val,s4x154.val,s4x155.val,s4x156.val,s4x157.val,s4x158.val,s4x159.val,s4x160.val,s4x161.val,s4x162.val,s4x163.val,s4x164.val,s4x165.val,s4x166.val,s4x167.val,s4x168.val,s4x169.val,s4x170.val,s4x171.val,s4x172.val,s4x173.val,s4x174.val,s4x175.val,s4x176.val,s4x177.val,s4x178.val,s4x179.val,s4x180.val,s4x181.val,s4x182.val,s4x183.val,s4x184.val,s4x185.val,s4x186.val,s4x187.val,s4x188.val,s4x189.val,s4x190.val,s4x191.val,s4x192.val,s4x193.val,s4x194.val,s4x195.val,s4x196.val,s4x197.val,s4x198.val,s4x199.val,s4x200.val,s4x201.val,s4x202.val,s4x203.val,s4x204.val,s4x205.val,s4x206.val,s4x207.val,s4x208.val,s4x209.val,s4x210.val,s4x211.val,s4x212.val,s4x213.val,s4x214.val,s4x215.val,s4x216.val,s4x217.val,s4x218.val,s4x219.val,s4x220.val,s4x221.val,s4x222.val,s4x223.val,s4x224.val,s4x225.val,s4x226.val,s4x227.val] :=
  (shelves_add (stored_shelf (i:=20) marketProof4 (by decide) s4x20.eq)
    (shelves_add (stored_shelf (i:=21) marketProof4 (by decide) s4x21.eq)
    (shelves_add (stored_shelf (i:=22) marketProof4 (by decide) s4x22.eq)
    (shelves_add (stored_shelf (i:=23) marketProof4 (by decide) s4x23.eq)
    (shelves_add (stored_shelf (i:=24) marketProof4 (by decide) s4x24.eq)
    (shelves_add (stored_shelf (i:=25) marketProof4 (by decide) s4x25.eq)
    (shelves_add (stored_shelf (i:=26) marketProof4 (by decide) s4x26.eq)
    (shelves_add (stored_shelf (i:=27) marketProof4 (by decide) s4x27.eq)
    (shelves_add (stored_shelf (i:=28) marketProof4 (by decide) s4x28.eq)
    (shelves_add (stored_shelf (i:=29) marketProof4 (by decide) s4x29.eq)
    (shelves_add (stored_shelf (i:=30) marketProof4 (by decide) s4x30.eq)
    (shelves_add (stored_shelf (i:=31) marketProof4 (by decide) s4x31.eq)
    (shelves_add (stored_shelf (i:=32) marketProof4 (by decide) s4x32.eq)
    (shelves_add (stored_shelf (i:=33) marketProof4 (by decide) s4x33.eq)
    (shelves_add (stored_shelf (i:=34) marketProof4 (by decide) s4x34.eq)
    (shelves_add (stored_shelf (i:=35) marketProof4 (by decide) s4x35.eq)
    (shelves_add (stored_shelf (i:=36) marketProof4 (by decide) s4x36.eq)
    (shelves_add (stored_shelf (i:=37) marketProof4 (by decide) s4x37.eq)
    (shelves_add (stored_shelf (i:=38) marketProof4 (by decide) s4x38.eq)
    (shelves_add (stored_shelf (i:=39) marketProof4 (by decide) s4x39.eq)
    shelfProof4Row40))))))))))))))))))))

theorem shelfProof4 : shelves 4 0 shelves4 :=
  (shelves_add (stored_shelf (i:=0) marketProof4 (by decide) s4x0.eq)
    (shelves_add (stored_shelf (i:=1) marketProof4 (by decide) s4x1.eq)
    (shelves_add (stored_shelf (i:=2) marketProof4 (by decide) s4x2.eq)
    (shelves_add (stored_shelf (i:=3) marketProof4 (by decide) s4x3.eq)
    (shelves_add (stored_shelf (i:=4) marketProof4 (by decide) s4x4.eq)
    (shelves_add (stored_shelf (i:=5) marketProof4 (by decide) s4x5.eq)
    (shelves_add (stored_shelf (i:=6) marketProof4 (by decide) s4x6.eq)
    (shelves_add (stored_shelf (i:=7) marketProof4 (by decide) s4x7.eq)
    (shelves_add (stored_shelf (i:=8) marketProof4 (by decide) s4x8.eq)
    (shelves_add (stored_shelf (i:=9) marketProof4 (by decide) s4x9.eq)
    (shelves_add (stored_shelf (i:=10) marketProof4 (by decide) s4x10.eq)
    (shelves_add (stored_shelf (i:=11) marketProof4 (by decide) s4x11.eq)
    (shelves_add (stored_shelf (i:=12) marketProof4 (by decide) s4x12.eq)
    (shelves_add (stored_shelf (i:=13) marketProof4 (by decide) s4x13.eq)
    (shelves_add (stored_shelf (i:=14) marketProof4 (by decide) s4x14.eq)
    (shelves_add (stored_shelf (i:=15) marketProof4 (by decide) s4x15.eq)
    (shelves_add (stored_shelf (i:=16) marketProof4 (by decide) s4x16.eq)
    (shelves_add (stored_shelf (i:=17) marketProof4 (by decide) s4x17.eq)
    (shelves_add (stored_shelf (i:=18) marketProof4 (by decide) s4x18.eq)
    (shelves_add (stored_shelf (i:=19) marketProof4 (by decide) s4x19.eq)
    shelfProof4Row20))))))))))))))))))))

end OrderTriple.Witness
