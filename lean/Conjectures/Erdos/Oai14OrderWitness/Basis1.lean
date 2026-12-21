import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Inv1
/-
SPDX-License-Identifier: Apache-2.0

Coverage certificates for inventory 1. The adjacent ranges meet exactly.
-/

namespace OrderTriple.Witness
open Packed

theorem stockProof1 : rangeStock 1 (firstKey 1) (lastKey 1) crops1 :=
  (stock_cons (stock_checked 1 0 4096 _ 5 12 c1z0Base.eq c1z0.eq)
    (stock_cons (stock_checked 1 4096 8192 _ 5 12 c1z1Base.eq c1z1.eq)
    (stock_cons (stock_checked 1 8192 12288 _ 5 12 c1z2Base.eq c1z2.eq)
    (stock_cons (stock_checked 1 12288 16384 _ 5 12 c1z3Base.eq c1z3.eq)
    (stock_cons (stock_checked 1 16384 20480 _ 5 12 c1z4Base.eq c1z4.eq)
    (stock_cons (stock_checked 1 20480 24576 _ 5 12 c1z5Base.eq c1z5.eq)
    (stock_cons (stock_checked 1 24576 35456 _ 5 12 c1z6Base.eq c1z6.eq)
    (stock_cons (stock_checked 1 35456 99200 _ 5 12 c1z7Base.eq c1z7.eq)
    (stock_cons (stock_checked 1 99200 262400 _ 5 12 c1z8Base.eq c1z8.eq)
    (stock_cons (stock_checked 1 262400 688256 _ 5 12 c1z9Base.eq c1z9.eq)
    (stock_cons (stock_checked 1 688256 3702784 _ 7 12 c1z10Base.eq c1z10.eq)
    (stock_cons (stock_checked 1 3702784 37257216 _ 10 12 c1z11Base.eq c1z11.eq)
    (stock_cons (stock_checked 1 37257216 70811648 _ 10 10 c1z12Base.eq c1z12.eq)
    (stock_cons (stock_checked 1 70811648 87588864 _ 9 9 c1z13Base.eq c1z13.eq)
    (stock_cons (stock_checked 1 87588864 137438957440 _ 7 12 c1z14Base.eq c1z14.eq)
    (stock_cons (stock_checked 1 137438957440 137438961536 _ 5 12 c1z15Base.eq c1z15.eq)
    (stock_cons (stock_checked 1 137438961536 137438986880 _ 5 12 c1z16Base.eq c1z16.eq)
    (stock_cons (stock_checked 1 137438986880 137439215616 _ 5 12 c1z17Base.eq c1z17.eq)
    (stock_cons (stock_checked 1 137439215616 137447473152 _ 8 12 c1z18Base.eq c1z18.eq)
    (stock_cons (stock_checked 1 137447473152 137481027584 _ 10 11 c1z19Base.eq c1z19.eq)
    (stock_cons (stock_checked 1 137481027584 137485221888 _ 7 7 c1z20Base.eq c1z20.eq)
    (stock_cons (stock_checked 1 137485221888 274877910912 _ 5 12 c1z21Base.eq c1z21.eq)
    (stock_cons (stock_checked 1 274877910912 274877915008 _ 5 12 c1z22Base.eq c1z22.eq)
    (stock_cons (stock_checked 1 274877915008 274878136320 _ 5 12 c1z23Base.eq c1z23.eq)
    (stock_cons (stock_checked 1 274878136320 274911592448 _ 10 12 c1z24Base.eq c1z24.eq)
    (stock_cons (stock_checked 1 274911592448 412316863232 _ 7 12 c1z25Base.eq c1z25.eq)
    (stock_cons (stock_checked 1 412316863232 412316893440 _ 5 12 c1z26Base.eq c1z26.eq)
    (stock_cons (stock_checked 1 412316893440 412319842304 _ 7 12 c1z27Base.eq c1z27.eq)
    (stock_cons (stock_checked 1 412319842304 549755816704 _ 10 12 c1z28Base.eq c1z28.eq)
    (stock_cons (stock_checked 1 549755816704 549755977728 _ 5 12 c1z29Base.eq c1z29.eq)
    (stock_cons (stock_checked 1 549755977728 687194768768 _ 10 12 c1z30Base.eq c1z30.eq)
    (stock_cons (stock_checked 1 687194768768 687194996736 _ 5 12 c1z31Base.eq c1z31.eq)
    (stock_cons (stock_checked 1 687194996736 687211773952 _ 9 11 c1z32Base.eq c1z32.eq)
    (stock_cons (stock_checked 1 687211773952 824633982976 _ 7 12 c1z33Base.eq c1z33.eq)
    (stock_cons (stock_checked 1 824633982976 962072838144 _ 9 12 c1z34Base.eq c1z34.eq)
    (stock_cons (stock_checked 1 962072838144 1236950581248 _ 10 12 c1z35Base.eq c1z35.eq)
    (stock_cons (stock_checked 1 1236950581248 1511828488320 _ 9 12 c1z36Base.eq c1z36.eq)
    (stock_cons (stock_checked 1 1511828488320 2061585383424 _ 9 12 c1z37Base.eq c1z37.eq)
    (stock_single (stock_checked 1 2061585383424 8796093022208 _ 9 11 c1z38Base.eq c1z38.eq))))))))))))))))))))))))))))))))))))))))

theorem bankProof1Row60 : bank 1 60 [b1x60.val,b1x61.val,b1x62.val,b1x63.val,b1x64.val] :=
  (bank_add (stored_bucket (d:=60) stockProof1 b1x60.eq)
    (bank_add (stored_bucket (d:=61) stockProof1 b1x61.eq)
    (bank_add (stored_bucket (d:=62) stockProof1 b1x62.eq)
    (bank_add (stored_bucket (d:=63) stockProof1 b1x63.eq)
    (bank_add (stored_bucket (d:=64) stockProof1 b1x64.eq)
    (bank_end (r:=1) (d:=65) (by decide)))))))

theorem bankProof1Row45 : bank 1 45 [b1x45.val,b1x46.val,b1x47.val,b1x48.val,b1x49.val,b1x50.val,b1x51.val,b1x52.val,b1x53.val,b1x54.val,b1x55.val,b1x56.val,b1x57.val,b1x58.val,b1x59.val,b1x60.val,b1x61.val,b1x62.val,b1x63.val,b1x64.val] :=
  (bank_add (stored_bucket (d:=45) stockProof1 b1x45.eq)
    (bank_add (stored_bucket (d:=46) stockProof1 b1x46.eq)
    (bank_add (stored_bucket (d:=47) stockProof1 b1x47.eq)
    (bank_add (stored_bucket (d:=48) stockProof1 b1x48.eq)
    (bank_add (stored_bucket (d:=49) stockProof1 b1x49.eq)
    (bank_add (stored_bucket (d:=50) stockProof1 b1x50.eq)
    (bank_add (stored_bucket (d:=51) stockProof1 b1x51.eq)
    (bank_add (stored_bucket (d:=52) stockProof1 b1x52.eq)
    (bank_add (stored_bucket (d:=53) stockProof1 b1x53.eq)
    (bank_add (stored_bucket (d:=54) stockProof1 b1x54.eq)
    (bank_add (stored_bucket (d:=55) stockProof1 b1x55.eq)
    (bank_add (stored_bucket (d:=56) stockProof1 b1x56.eq)
    (bank_add (stored_bucket (d:=57) stockProof1 b1x57.eq)
    (bank_add (stored_bucket (d:=58) stockProof1 b1x58.eq)
    (bank_add (stored_bucket (d:=59) stockProof1 b1x59.eq)
    bankProof1Row60)))))))))))))))

theorem bankProof1Row30 : bank 1 30 [b1x30.val,b1x31.val,b1x32.val,b1x33.val,b1x34.val,b1x35.val,b1x36.val,b1x37.val,b1x38.val,b1x39.val,b1x40.val,b1x41.val,b1x42.val,b1x43.val,b1x44.val,b1x45.val,b1x46.val,b1x47.val,b1x48.val,b1x49.val,b1x50.val,b1x51.val,b1x52.val,b1x53.val,b1x54.val,b1x55.val,b1x56.val,b1x57.val,b1x58.val,b1x59.val,b1x60.val,b1x61.val,b1x62.val,b1x63.val,b1x64.val] :=
  (bank_add (stored_bucket (d:=30) stockProof1 b1x30.eq)
    (bank_add (stored_bucket (d:=31) stockProof1 b1x31.eq)
    (bank_add (stored_bucket (d:=32) stockProof1 b1x32.eq)
    (bank_add (stored_bucket (d:=33) stockProof1 b1x33.eq)
    (bank_add (stored_bucket (d:=34) stockProof1 b1x34.eq)
    (bank_add (stored_bucket (d:=35) stockProof1 b1x35.eq)
    (bank_add (stored_bucket (d:=36) stockProof1 b1x36.eq)
    (bank_add (stored_bucket (d:=37) stockProof1 b1x37.eq)
    (bank_add (stored_bucket (d:=38) stockProof1 b1x38.eq)
    (bank_add (stored_bucket (d:=39) stockProof1 b1x39.eq)
    (bank_add (stored_bucket (d:=40) stockProof1 b1x40.eq)
    (bank_add (stored_bucket (d:=41) stockProof1 b1x41.eq)
    (bank_add (stored_bucket (d:=42) stockProof1 b1x42.eq)
    (bank_add (stored_bucket (d:=43) stockProof1 b1x43.eq)
    (bank_add (stored_bucket (d:=44) stockProof1 b1x44.eq)
    bankProof1Row45)))))))))))))))

theorem bankProof1Row15 : bank 1 15 [b1x15.val,b1x16.val,b1x17.val,b1x18.val,b1x19.val,b1x20.val,b1x21.val,b1x22.val,b1x23.val,b1x24.val,b1x25.val,b1x26.val,b1x27.val,b1x28.val,b1x29.val,b1x30.val,b1x31.val,b1x32.val,b1x33.val,b1x34.val,b1x35.val,b1x36.val,b1x37.val,b1x38.val,b1x39.val,b1x40.val,b1x41.val,b1x42.val,b1x43.val,b1x44.val,b1x45.val,b1x46.val,b1x47.val,b1x48.val,b1x49.val,b1x50.val,b1x51.val,b1x52.val,b1x53.val,b1x54.val,b1x55.val,b1x56.val,b1x57.val,b1x58.val,b1x59.val,b1x60.val,b1x61.val,b1x62.val,b1x63.val,b1x64.val] :=
  (bank_add (stored_bucket (d:=15) stockProof1 b1x15.eq)
    (bank_add (stored_bucket (d:=16) stockProof1 b1x16.eq)
    (bank_add (stored_bucket (d:=17) stockProof1 b1x17.eq)
    (bank_add (stored_bucket (d:=18) stockProof1 b1x18.eq)
    (bank_add (stored_bucket (d:=19) stockProof1 b1x19.eq)
    (bank_add (stored_bucket (d:=20) stockProof1 b1x20.eq)
    (bank_add (stored_bucket (d:=21) stockProof1 b1x21.eq)
    (bank_add (stored_bucket (d:=22) stockProof1 b1x22.eq)
    (bank_add (stored_bucket (d:=23) stockProof1 b1x23.eq)
    (bank_add (stored_bucket (d:=24) stockProof1 b1x24.eq)
    (bank_add (stored_bucket (d:=25) stockProof1 b1x25.eq)
    (bank_add (stored_bucket (d:=26) stockProof1 b1x26.eq)
    (bank_add (stored_bucket (d:=27) stockProof1 b1x27.eq)
    (bank_add (stored_bucket (d:=28) stockProof1 b1x28.eq)
    (bank_add (stored_bucket (d:=29) stockProof1 b1x29.eq)
    bankProof1Row30)))))))))))))))

theorem bankProof1 : bank 1 0 bank1 :=
  (bank_add (stored_bucket (d:=0) stockProof1 b1x0.eq)
    (bank_add (stored_bucket (d:=1) stockProof1 b1x1.eq)
    (bank_add (stored_bucket (d:=2) stockProof1 b1x2.eq)
    (bank_add (stored_bucket (d:=3) stockProof1 b1x3.eq)
    (bank_add (stored_bucket (d:=4) stockProof1 b1x4.eq)
    (bank_add (stored_bucket (d:=5) stockProof1 b1x5.eq)
    (bank_add (stored_bucket (d:=6) stockProof1 b1x6.eq)
    (bank_add (stored_bucket (d:=7) stockProof1 b1x7.eq)
    (bank_add (stored_bucket (d:=8) stockProof1 b1x8.eq)
    (bank_add (stored_bucket (d:=9) stockProof1 b1x9.eq)
    (bank_add (stored_bucket (d:=10) stockProof1 b1x10.eq)
    (bank_add (stored_bucket (d:=11) stockProof1 b1x11.eq)
    (bank_add (stored_bucket (d:=12) stockProof1 b1x12.eq)
    (bank_add (stored_bucket (d:=13) stockProof1 b1x13.eq)
    (bank_add (stored_bucket (d:=14) stockProof1 b1x14.eq)
    bankProof1Row15)))))))))))))))

theorem rowProof1x0 : rowGroup 1 0 0 di1a0 :=
  (group_add (panels_sound (f:=0) bankProof1 0 2 _ 0 p1x0y0Base.eq p1x0y0.eq)
    (group_end (f:=0) (j:=2) (by decide) 1))

theorem rowProof1x1 : rowGroup 1 1 0 di1a1 :=
  (group_add (panels_sound (f:=1) bankProof1 0 4 _ 0 p1x1y0Base.eq p1x1y0.eq)
    (group_end (f:=1) (j:=4) (by decide) 1))

theorem rowProof1x2 : rowGroup 1 2 0 di1a2 :=
  (group_add (panels_sound (f:=2) bankProof1 0 6 _ 0 p1x2y0Base.eq p1x2y0.eq)
    (group_end (f:=2) (j:=6) (by decide) 1))

theorem rowProof1x3 : rowGroup 1 3 0 di1a3 :=
  (group_add (panels_sound (f:=3) bankProof1 0 8 _ 0 p1x3y0Base.eq p1x3y0.eq)
    (group_end (f:=3) (j:=8) (by decide) 1))

theorem rowProof1x4 : rowGroup 1 4 0 di1a4 :=
  (group_add (panels_sound (f:=4) bankProof1 0 10 _ 0 p1x4y0Base.eq p1x4y0.eq)
    (group_end (f:=4) (j:=10) (by decide) 1))

theorem rowProof1x5 : rowGroup 1 5 0 di1a5 :=
  (group_add (panels_sound (f:=5) bankProof1 0 12 _ 0 p1x5y0Base.eq p1x5y0.eq)
    (group_end (f:=5) (j:=12) (by decide) 1))

theorem rowProof1x6 : rowGroup 1 6 0 di1a6 :=
  (group_add (panels_sound (f:=6) bankProof1 0 14 _ 0 p1x6y0Base.eq p1x6y0.eq)
    (group_end (f:=6) (j:=14) (by decide) 1))

theorem rowProof1x7 : rowGroup 1 7 0 di1a7 :=
  (group_add (panels_sound (f:=7) bankProof1 0 16 _ 0 p1x7y0Base.eq p1x7y0.eq)
    (group_end (f:=7) (j:=16) (by decide) 1))

theorem rowProof1x8 : rowGroup 1 8 0 di1a8 :=
  (group_add (panels_sound (f:=8) bankProof1 0 18 _ 0 p1x8y0Base.eq p1x8y0.eq)
    (group_end (f:=8) (j:=18) (by decide) 1))

theorem rowProof1x9 : rowGroup 1 9 0 di1a9 :=
  (group_add (panels_sound (f:=9) bankProof1 0 20 _ 0 p1x9y0Base.eq p1x9y0.eq)
    (group_end (f:=9) (j:=20) (by decide) 1))

theorem rowProof1x10 : rowGroup 1 10 0 di1a10 :=
  (group_add (panels_sound (f:=10) bankProof1 0 22 _ 1 p1x10y0Base.eq p1x10y0.eq)
    (group_end (f:=10) (j:=22) (by decide) 1))

theorem rowProof1x11 : rowGroup 1 11 0 di1a11 :=
  (group_add (panels_sound (f:=11) bankProof1 0 24 _ 2 p1x11y0Base.eq p1x11y0.eq)
    (group_end (f:=11) (j:=24) (by decide) 1))

theorem rowProof1x12 : rowGroup 1 12 0 di1a12 :=
  (group_add (panels_sound (f:=12) bankProof1 0 26 _ 3 p1x12y0Base.eq p1x12y0.eq)
    (group_end (f:=12) (j:=26) (by decide) 1))

theorem rowProof1x13 : rowGroup 1 13 0 di1a13 :=
  (group_add (panels_sound (f:=13) bankProof1 0 28 _ 2 p1x13y0Base.eq p1x13y0.eq)
    (group_end (f:=13) (j:=28) (by decide) 1))

theorem rowProof1x14 : rowGroup 1 14 0 di1a14 :=
  (group_add (panels_sound (f:=14) bankProof1 0 30 _ 3 p1x14y0Base.eq p1x14y0.eq)
    (group_end (f:=14) (j:=30) (by decide) 1))

theorem rowProof1x15 : rowGroup 1 15 0 di1a15 :=
  (group_add (panels_sound (f:=15) bankProof1 0 32 _ 4 p1x15y0Base.eq p1x15y0.eq)
    (group_end (f:=15) (j:=32) (by decide) 1))

theorem rowProof1x16 : rowGroup 1 16 0 di1a16 :=
  (group_add (panels_sound (f:=16) bankProof1 0 34 _ 4 p1x16y0Base.eq p1x16y0.eq)
    (group_end (f:=16) (j:=34) (by decide) 1))

theorem rowProof1x17 : rowGroup 1 17 0 di1a17 :=
  (group_add (panels_sound (f:=17) bankProof1 0 36 _ 5 p1x17y0Base.eq p1x17y0.eq)
    (group_end (f:=17) (j:=36) (by decide) 1))

theorem rowProof1x18 : rowGroup 1 18 0 di1a18 :=
  (group_add (panels_sound (f:=18) bankProof1 0 38 _ 5 p1x18y0Base.eq p1x18y0.eq)
    (group_end (f:=18) (j:=38) (by decide) 1))

theorem rowProof1x19 : rowGroup 1 19 0 di1a19 :=
  (group_add (panels_sound (f:=19) bankProof1 0 40 _ 5 p1x19y0Base.eq p1x19y0.eq)
    (group_end (f:=19) (j:=40) (by decide) 1))

theorem rowProof1x20 : rowGroup 1 20 0 di1a20 :=
  (group_add (panels_sound (f:=20) bankProof1 0 42 _ 5 p1x20y0Base.eq p1x20y0.eq)
    (group_end (f:=20) (j:=42) (by decide) 1))

theorem rowProof1x21 : rowGroup 1 21 0 di1a21 :=
  (group_add (panels_sound (f:=21) bankProof1 0 44 _ 6 p1x21y0Base.eq p1x21y0.eq)
    (group_end (f:=21) (j:=44) (by decide) 1))

theorem rowProof1x22 : rowGroup 1 22 0 di1a22 :=
  (group_add (panels_sound (f:=22) bankProof1 0 46 _ 6 p1x22y0Base.eq p1x22y0.eq)
    (group_end (f:=22) (j:=46) (by decide) 1))

theorem rowProof1x23 : rowGroup 1 23 0 di1a23 :=
  (group_add (panels_sound (f:=23) bankProof1 0 48 _ 6 p1x23y0Base.eq p1x23y0.eq)
    (group_end (f:=23) (j:=48) (by decide) 1))

theorem rowProof1x24 : rowGroup 1 24 0 di1a24 :=
  (group_add (panels_sound (f:=24) bankProof1 0 50 _ 7 p1x24y0Base.eq p1x24y0.eq)
    (group_end (f:=24) (j:=50) (by decide) 1))

theorem rowProof1x25 : rowGroup 1 25 0 di1a25 :=
  (group_add (panels_sound (f:=25) bankProof1 0 52 _ 7 p1x25y0Base.eq p1x25y0.eq)
    (group_end (f:=25) (j:=52) (by decide) 1))

theorem rowProof1x26 : rowGroup 1 26 0 di1a26 :=
  (group_add (panels_sound (f:=26) bankProof1 0 54 _ 8 p1x26y0Base.eq p1x26y0.eq)
    (group_end (f:=26) (j:=54) (by decide) 1))

theorem rowProof1x27 : rowGroup 1 27 0 di1a27 :=
  (group_add (panels_sound (f:=27) bankProof1 0 56 _ 8 p1x27y0Base.eq p1x27y0.eq)
    (group_end (f:=27) (j:=56) (by decide) 1))

theorem rowProof1x28 : rowGroup 1 28 0 di1a28 :=
  (group_add (panels_sound (f:=28) bankProof1 0 58 _ 8 p1x28y0Base.eq p1x28y0.eq)
    (group_end (f:=28) (j:=58) (by decide) 1))

theorem rowProof1x29 : rowGroup 1 29 0 di1a29 :=
  (group_add (panels_sound (f:=29) bankProof1 0 60 _ 9 p1x29y0Base.eq p1x29y0.eq)
    (group_end (f:=29) (j:=60) (by decide) 1))

theorem rowProof1x30 : rowGroup 1 30 0 di1a30 :=
  (group_add (panels_sound (f:=30) bankProof1 0 62 _ 9 p1x30y0Base.eq p1x30y0.eq)
    (group_end (f:=30) (j:=62) (by decide) 1))

theorem rowProof1x31 : rowGroup 1 31 0 di1a31 :=
  (group_add (panels_sound (f:=31) bankProof1 0 64 _ 9 p1x31y0Base.eq p1x31y0.eq)
    (group_end (f:=31) (j:=64) (by decide) 1))

theorem rowProof1x32 : rowGroup 1 32 0 di1a32 :=
  (group_add (panels_sound (f:=32) bankProof1 0 66 _ 10 p1x32y0Base.eq p1x32y0.eq)
    (group_end (f:=32) (j:=66) (by decide) 1))

theorem rowProof1x33 : rowGroup 1 33 0 di1a33 :=
  (group_add (panels_sound (f:=33) bankProof1 0 68 _ 10 p1x33y0Base.eq p1x33y0.eq)
    (group_end (f:=33) (j:=68) (by decide) 1))

theorem rowProof1x34 : rowGroup 1 34 0 di1a34 :=
  (group_add (panels_sound (f:=34) bankProof1 0 70 _ 10 p1x34y0Base.eq p1x34y0.eq)
    (group_end (f:=34) (j:=70) (by decide) 1))

theorem rowProof1x35 : rowGroup 1 35 0 di1a35 :=
  (group_add (panels_sound (f:=35) bankProof1 0 72 _ 11 p1x35y0Base.eq p1x35y0.eq)
    (group_end (f:=35) (j:=72) (by decide) 1))

theorem rowProof1x36 : rowGroup 1 36 0 di1a36 :=
  (group_add (panels_sound (f:=36) bankProof1 0 74 _ 11 p1x36y0Base.eq p1x36y0.eq)
    (group_end (f:=36) (j:=74) (by decide) 1))

theorem rowProof1x37 : rowGroup 1 37 0 di1a37 :=
  (group_add (panels_sound (f:=37) bankProof1 0 76 _ 11 p1x37y0Base.eq p1x37y0.eq)
    (group_end (f:=37) (j:=76) (by decide) 1))

theorem rowProof1x38 : rowGroup 1 38 0 di1a38 :=
  (group_add (panels_sound (f:=38) bankProof1 0 78 _ 12 p1x38y0Base.eq p1x38y0.eq)
    (group_end (f:=38) (j:=78) (by decide) 1))

theorem rowProof1x39 : rowGroup 1 39 0 di1a39 :=
  (group_add (panels_sound (f:=39) bankProof1 0 80 _ 12 p1x39y0Base.eq p1x39y0.eq)
    (group_end (f:=39) (j:=80) (by decide) 1))

theorem rowProof1x40 : rowGroup 1 40 0 di1a40 :=
  (group_add (panels_sound (f:=40) bankProof1 0 82 _ 12 p1x40y0Base.eq p1x40y0.eq)
    (group_end (f:=40) (j:=82) (by decide) 1))

theorem rowProof1x41 : rowGroup 1 41 0 di1a41 :=
  (group_add (panels_sound (f:=41) bankProof1 0 84 _ 13 p1x41y0Base.eq p1x41y0.eq)
    (group_end (f:=41) (j:=84) (by decide) 1))

theorem rowProof1x42 : rowGroup 1 42 0 di1a42 :=
  (group_add (panels_sound (f:=42) bankProof1 0 86 _ 13 p1x42y0Base.eq p1x42y0.eq)
    (group_end (f:=42) (j:=86) (by decide) 1))

theorem rowProof1x43 : rowGroup 1 43 0 di1a43 :=
  (group_add (panels_sound (f:=43) bankProof1 0 88 _ 13 p1x43y0Base.eq p1x43y0.eq)
    (group_end (f:=43) (j:=88) (by decide) 1))

theorem rowProof1x44 : rowGroup 1 44 0 di1a44 :=
  (group_add (panels_sound (f:=44) bankProof1 0 90 _ 14 p1x44y0Base.eq p1x44y0.eq)
    (group_end (f:=44) (j:=90) (by decide) 1))

theorem rowProof1x45 : rowGroup 1 45 0 di1a45 :=
  (group_add (panels_sound (f:=45) bankProof1 0 92 _ 14 p1x45y0Base.eq p1x45y0.eq)
    (group_end (f:=45) (j:=92) (by decide) 1))

theorem rowProof1x46 : rowGroup 1 46 0 di1a46 :=
  (group_add (panels_sound (f:=46) bankProof1 0 94 _ 14 p1x46y0Base.eq p1x46y0.eq)
    (group_end (f:=46) (j:=94) (by decide) 1))

theorem rowProof1x47 : rowGroup 1 47 0 di1a47 :=
  (group_add (panels_sound (f:=47) bankProof1 0 60 _ 14 p1x47y0Base.eq p1x47y0.eq)
    (group_add (panels_sound (f:=47) bankProof1 60 36 _ 12 p1x47y60Base.eq p1x47y60.eq)
    (group_end (f:=47) (j:=96) (by decide) 1)))

theorem rowProof1x48 : rowGroup 1 48 0 di1a48 :=
  (group_add (panels_sound (f:=48) bankProof1 0 36 _ 14 p1x48y0Base.eq p1x48y0.eq)
    (group_add (panels_sound (f:=48) bankProof1 36 62 _ 13 p1x48y36Base.eq p1x48y36.eq)
    (group_end (f:=48) (j:=98) (by decide) 1)))

theorem rowProof1x49 : rowGroup 1 49 0 di1a49 :=
  (group_add (panels_sound (f:=49) bankProof1 0 1 _ 0 p1x49y0Base.eq p1x49y0.eq)
    (group_add (panels_sound (f:=49) bankProof1 1 7 _ 0 p1x49y1Base.eq p1x49y1.eq)
    (group_add (panels_sound (f:=49) bankProof1 8 39 _ 14 p1x49y8Base.eq p1x49y8.eq)
    (group_add (panels_sound (f:=49) bankProof1 47 53 _ 13 p1x49y47Base.eq p1x49y47.eq)
    (group_end (f:=49) (j:=100) (by decide) 1)))))

theorem rowProof1x50 : rowGroup 1 50 0 di1a50 :=
  (group_add (panels_sound (f:=50) bankProof1 0 1 _ 0 p1x50y0Base.eq p1x50y0.eq)
    (group_add (panels_sound (f:=50) bankProof1 1 7 _ 0 p1x50y1Base.eq p1x50y1.eq)
    (group_add (panels_sound (f:=50) bankProof1 8 26 _ 14 p1x50y8Base.eq p1x50y8.eq)
    (group_add (panels_sound (f:=50) bankProof1 34 68 _ 14 p1x50y34Base.eq p1x50y34.eq)
    (group_end (f:=50) (j:=102) (by decide) 1)))))

theorem rowProof1x51 : rowGroup 1 51 0 di1a51 :=
  (group_add (panels_sound (f:=51) bankProof1 0 1 _ 0 p1x51y0Base.eq p1x51y0.eq)
    (group_add (panels_sound (f:=51) bankProof1 1 7 _ 0 p1x51y1Base.eq p1x51y1.eq)
    (group_add (panels_sound (f:=51) bankProof1 8 19 _ 14 p1x51y8Base.eq p1x51y8.eq)
    (group_add (panels_sound (f:=51) bankProof1 27 44 _ 14 p1x51y27Base.eq p1x51y27.eq)
    (group_add (panels_sound (f:=51) bankProof1 71 33 _ 13 p1x51y71Base.eq p1x51y71.eq)
    (group_end (f:=51) (j:=104) (by decide) 1))))))

theorem rowProof1x52 : rowGroup 1 52 0 di1a52 :=
  (group_add (panels_sound (f:=52) bankProof1 0 1 _ 0 p1x52y0Base.eq p1x52y0.eq)
    (group_add (panels_sound (f:=52) bankProof1 1 7 _ 0 p1x52y1Base.eq p1x52y1.eq)
    (group_add (panels_sound (f:=52) bankProof1 8 14 _ 14 p1x52y8Base.eq p1x52y8.eq)
    (group_add (panels_sound (f:=52) bankProof1 22 23 _ 14 p1x52y22Base.eq p1x52y22.eq)
    (group_add (panels_sound (f:=52) bankProof1 45 61 _ 14 p1x52y45Base.eq p1x52y45.eq)
    (group_end (f:=52) (j:=106) (by decide) 1))))))

theorem rowProof1x53 : rowGroup 1 53 0 di1a53 :=
  (group_add (panels_sound (f:=53) bankProof1 0 1 _ 0 p1x53y0Base.eq p1x53y0.eq)
    (group_add (panels_sound (f:=53) bankProof1 1 7 _ 0 p1x53y1Base.eq p1x53y1.eq)
    (group_add (panels_sound (f:=53) bankProof1 8 1 _ 0 p1x53y8Base.eq p1x53y8.eq)
    (group_add (panels_sound (f:=53) bankProof1 9 3 _ 0 p1x53y9Base.eq p1x53y9.eq)
    (group_add (panels_sound (f:=53) bankProof1 12 11 _ 14 p1x53y12Base.eq p1x53y12.eq)
    (group_add (panels_sound (f:=53) bankProof1 23 19 _ 14 p1x53y23Base.eq p1x53y23.eq)
    (group_add (panels_sound (f:=53) bankProof1 42 39 _ 14 p1x53y42Base.eq p1x53y42.eq)
    (group_add (panels_sound (f:=53) bankProof1 81 27 _ 13 p1x53y81Base.eq p1x53y81.eq)
    (group_end (f:=53) (j:=108) (by decide) 1)))))))))

theorem rowProof1x54 : rowGroup 1 54 0 di1a54 :=
  (group_add (panels_sound (f:=54) bankProof1 0 1 _ 0 p1x54y0Base.eq p1x54y0.eq)
    (group_add (panels_sound (f:=54) bankProof1 1 7 _ 0 p1x54y1Base.eq p1x54y1.eq)
    (group_add (panels_sound (f:=54) bankProof1 8 1 _ 0 p1x54y8Base.eq p1x54y8.eq)
    (group_add (panels_sound (f:=54) bankProof1 9 3 _ 0 p1x54y9Base.eq p1x54y9.eq)
    (group_add (panels_sound (f:=54) bankProof1 12 10 _ 14 p1x54y12Base.eq p1x54y12.eq)
    (group_add (panels_sound (f:=54) bankProof1 22 12 _ 14 p1x54y22Base.eq p1x54y22.eq)
    (group_add (panels_sound (f:=54) bankProof1 34 20 _ 14 p1x54y34Base.eq p1x54y34.eq)
    (group_add (panels_sound (f:=54) bankProof1 54 43 _ 14 p1x54y54Base.eq p1x54y54.eq)
    (group_add (panels_sound (f:=54) bankProof1 97 13 _ 13 p1x54y97Base.eq p1x54y97.eq)
    (group_end (f:=54) (j:=110) (by decide) 1))))))))))

theorem rowProof1x55 : rowGroup 1 55 0 di1a55 :=
  (group_add (panels_sound (f:=55) bankProof1 0 1 _ 0 p1x55y0Base.eq p1x55y0.eq)
    (group_add (panels_sound (f:=55) bankProof1 1 7 _ 0 p1x55y1Base.eq p1x55y1.eq)
    (group_add (panels_sound (f:=55) bankProof1 8 1 _ 0 p1x55y8Base.eq p1x55y8.eq)
    (group_add (panels_sound (f:=55) bankProof1 9 3 _ 0 p1x55y9Base.eq p1x55y9.eq)
    (group_add (panels_sound (f:=55) bankProof1 12 1 _ 0 p1x55y12Base.eq p1x55y12.eq)
    (group_add (panels_sound (f:=55) bankProof1 13 1 _ 0 p1x55y13Base.eq p1x55y13.eq)
    (group_add (panels_sound (f:=55) bankProof1 14 9 _ 14 p1x55y14Base.eq p1x55y14.eq)
    (group_add (panels_sound (f:=55) bankProof1 23 11 _ 14 p1x55y23Base.eq p1x55y23.eq)
    (group_add (panels_sound (f:=55) bankProof1 34 15 _ 14 p1x55y34Base.eq p1x55y34.eq)
    (group_add (panels_sound (f:=55) bankProof1 49 25 _ 14 p1x55y49Base.eq p1x55y49.eq)
    (group_add (panels_sound (f:=55) bankProof1 74 38 _ 14 p1x55y74Base.eq p1x55y74.eq)
    (group_end (f:=55) (j:=112) (by decide) 1))))))))))))

theorem rowProof1x56 : rowGroup 1 56 0 di1a56 :=
  (group_add (panels_sound (f:=56) bankProof1 0 1 _ 0 p1x56y0Base.eq p1x56y0.eq)
    (group_add (panels_sound (f:=56) bankProof1 1 7 _ 0 p1x56y1Base.eq p1x56y1.eq)
    (group_add (panels_sound (f:=56) bankProof1 8 1 _ 0 p1x56y8Base.eq p1x56y8.eq)
    (group_add (panels_sound (f:=56) bankProof1 9 3 _ 0 p1x56y9Base.eq p1x56y9.eq)
    (group_add (panels_sound (f:=56) bankProof1 12 1 _ 0 p1x56y12Base.eq p1x56y12.eq)
    (group_add (panels_sound (f:=56) bankProof1 13 1 _ 0 p1x56y13Base.eq p1x56y13.eq)
    (group_add (panels_sound (f:=56) bankProof1 14 1 _ 0 p1x56y14Base.eq p1x56y14.eq)
    (group_add (panels_sound (f:=56) bankProof1 15 3 _ 0 p1x56y15Base.eq p1x56y15.eq)
    (group_add (panels_sound (f:=56) bankProof1 18 5 _ 14 p1x56y18Base.eq p1x56y18.eq)
    (group_add (panels_sound (f:=56) bankProof1 23 8 _ 14 p1x56y23Base.eq p1x56y23.eq)
    (group_add (panels_sound (f:=56) bankProof1 31 11 _ 14 p1x56y31Base.eq p1x56y31.eq)
    (group_add (panels_sound (f:=56) bankProof1 42 14 _ 14 p1x56y42Base.eq p1x56y42.eq)
    (group_add (panels_sound (f:=56) bankProof1 56 23 _ 14 p1x56y56Base.eq p1x56y56.eq)
    (group_add (panels_sound (f:=56) bankProof1 79 35 _ 14 p1x56y79Base.eq p1x56y79.eq)
    (group_end (f:=56) (j:=114) (by decide) 1)))))))))))))))

theorem rowProof1x57 : rowGroup 1 57 0 di1a57 :=
  (group_add (panels_sound (f:=57) bankProof1 0 1 _ 0 p1x57y0Base.eq p1x57y0.eq)
    (group_add (panels_sound (f:=57) bankProof1 1 7 _ 0 p1x57y1Base.eq p1x57y1.eq)
    (group_add (panels_sound (f:=57) bankProof1 8 1 _ 0 p1x57y8Base.eq p1x57y8.eq)
    (group_add (panels_sound (f:=57) bankProof1 9 3 _ 0 p1x57y9Base.eq p1x57y9.eq)
    (group_add (panels_sound (f:=57) bankProof1 12 1 _ 0 p1x57y12Base.eq p1x57y12.eq)
    (group_add (panels_sound (f:=57) bankProof1 13 1 _ 0 p1x57y13Base.eq p1x57y13.eq)
    (group_add (panels_sound (f:=57) bankProof1 14 1 _ 0 p1x57y14Base.eq p1x57y14.eq)
    (group_add (panels_sound (f:=57) bankProof1 15 3 _ 0 p1x57y15Base.eq p1x57y15.eq)
    (group_add (panels_sound (f:=57) bankProof1 18 4 _ 14 p1x57y18Base.eq p1x57y18.eq)
    (group_add (panels_sound (f:=57) bankProof1 22 6 _ 14 p1x57y22Base.eq p1x57y22.eq)
    (group_add (panels_sound (f:=57) bankProof1 28 6 _ 14 p1x57y28Base.eq p1x57y28.eq)
    (group_add (panels_sound (f:=57) bankProof1 34 8 _ 14 p1x57y34Base.eq p1x57y34.eq)
    (group_add (panels_sound (f:=57) bankProof1 42 11 _ 14 p1x57y42Base.eq p1x57y42.eq)
    (group_add (panels_sound (f:=57) bankProof1 53 15 _ 14 p1x57y53Base.eq p1x57y53.eq)
    (group_add (panels_sound (f:=57) bankProof1 68 24 _ 14 p1x57y68Base.eq p1x57y68.eq)
    (group_add (panels_sound (f:=57) bankProof1 92 24 _ 14 p1x57y92Base.eq p1x57y92.eq)
    (group_end (f:=57) (j:=116) (by decide) 1)))))))))))))))))

theorem rowProof1x58 : rowGroup 1 58 0 di1a58 :=
  (group_add (panels_sound (f:=58) bankProof1 0 1 _ 0 p1x58y0Base.eq p1x58y0.eq)
    (group_add (panels_sound (f:=58) bankProof1 1 7 _ 0 p1x58y1Base.eq p1x58y1.eq)
    (group_add (panels_sound (f:=58) bankProof1 8 1 _ 0 p1x58y8Base.eq p1x58y8.eq)
    (group_add (panels_sound (f:=58) bankProof1 9 3 _ 0 p1x58y9Base.eq p1x58y9.eq)
    (group_add (panels_sound (f:=58) bankProof1 12 1 _ 0 p1x58y12Base.eq p1x58y12.eq)
    (group_add (panels_sound (f:=58) bankProof1 13 1 _ 0 p1x58y13Base.eq p1x58y13.eq)
    (group_add (panels_sound (f:=58) bankProof1 14 1 _ 0 p1x58y14Base.eq p1x58y14.eq)
    (group_add (panels_sound (f:=58) bankProof1 15 3 _ 0 p1x58y15Base.eq p1x58y15.eq)
    (group_add (panels_sound (f:=58) bankProof1 18 4 _ 14 p1x58y18Base.eq p1x58y18.eq)
    (group_add (panels_sound (f:=58) bankProof1 22 3 _ 14 p1x58y22Base.eq p1x58y22.eq)
    (group_add (panels_sound (f:=58) bankProof1 25 6 _ 14 p1x58y25Base.eq p1x58y25.eq)
    (group_add (panels_sound (f:=58) bankProof1 31 6 _ 14 p1x58y31Base.eq p1x58y31.eq)
    (group_add (panels_sound (f:=58) bankProof1 37 7 _ 14 p1x58y37Base.eq p1x58y37.eq)
    (group_add (panels_sound (f:=58) bankProof1 44 9 _ 14 p1x58y44Base.eq p1x58y44.eq)
    (group_add (panels_sound (f:=58) bankProof1 53 12 _ 14 p1x58y53Base.eq p1x58y53.eq)
    (group_add (panels_sound (f:=58) bankProof1 65 17 _ 14 p1x58y65Base.eq p1x58y65.eq)
    (group_add (panels_sound (f:=58) bankProof1 82 34 _ 14 p1x58y82Base.eq p1x58y82.eq)
    (group_add (panels_sound (f:=58) bankProof1 116 2 _ 13 p1x58y116Base.eq p1x58y116.eq)
    (group_end (f:=58) (j:=118) (by decide) 1)))))))))))))))))))

theorem rowProof1x59 : rowGroup 1 59 0 di1a59 :=
  (group_add (panels_sound (f:=59) bankProof1 0 1 _ 0 p1x59y0Base.eq p1x59y0.eq)
    (group_add (panels_sound (f:=59) bankProof1 1 7 _ 0 p1x59y1Base.eq p1x59y1.eq)
    (group_add (panels_sound (f:=59) bankProof1 8 1 _ 0 p1x59y8Base.eq p1x59y8.eq)
    (group_add (panels_sound (f:=59) bankProof1 9 3 _ 0 p1x59y9Base.eq p1x59y9.eq)
    (group_add (panels_sound (f:=59) bankProof1 12 1 _ 0 p1x59y12Base.eq p1x59y12.eq)
    (group_add (panels_sound (f:=59) bankProof1 13 1 _ 0 p1x59y13Base.eq p1x59y13.eq)
    (group_add (panels_sound (f:=59) bankProof1 14 1 _ 0 p1x59y14Base.eq p1x59y14.eq)
    (group_add (panels_sound (f:=59) bankProof1 15 3 _ 0 p1x59y15Base.eq p1x59y15.eq)
    (group_add (panels_sound (f:=59) bankProof1 18 1 _ 14 p1x59y18Base.eq p1x59y18.eq)
    (group_add (panels_sound (f:=59) bankProof1 19 3 _ 14 p1x59y19Base.eq p1x59y19.eq)
    (group_add (panels_sound (f:=59) bankProof1 22 1 _ 14 p1x59y22Base.eq p1x59y22.eq)
    (group_add (panels_sound (f:=59) bankProof1 23 4 _ 14 p1x59y23Base.eq p1x59y23.eq)
    (group_add (panels_sound (f:=59) bankProof1 27 3 _ 14 p1x59y27Base.eq p1x59y27.eq)
    (group_add (panels_sound (f:=59) bankProof1 30 5 _ 14 p1x59y30Base.eq p1x59y30.eq)
    (group_add (panels_sound (f:=59) bankProof1 35 5 _ 14 p1x59y35Base.eq p1x59y35.eq)
    (group_add (panels_sound (f:=59) bankProof1 40 6 _ 14 p1x59y40Base.eq p1x59y40.eq)
    (group_add (panels_sound (f:=59) bankProof1 46 7 _ 14 p1x59y46Base.eq p1x59y46.eq)
    (group_add (panels_sound (f:=59) bankProof1 53 9 _ 14 p1x59y53Base.eq p1x59y53.eq)
    (group_add (panels_sound (f:=59) bankProof1 62 11 _ 14 p1x59y62Base.eq p1x59y62.eq)
    (group_add (panels_sound (f:=59) bankProof1 73 17 _ 14 p1x59y73Base.eq p1x59y73.eq)
    (group_add (panels_sound (f:=59) bankProof1 90 30 _ 14 p1x59y90Base.eq p1x59y90.eq)
    (group_end (f:=59) (j:=120) (by decide) 1))))))))))))))))))))))

theorem rowProof1x60 : rowGroup 1 60 0 di1a60 :=
  (group_add (panels_sound (f:=60) bankProof1 0 1 _ 0 p1x60y0Base.eq p1x60y0.eq)
    (group_add (panels_sound (f:=60) bankProof1 1 7 _ 0 p1x60y1Base.eq p1x60y1.eq)
    (group_add (panels_sound (f:=60) bankProof1 8 1 _ 0 p1x60y8Base.eq p1x60y8.eq)
    (group_add (panels_sound (f:=60) bankProof1 9 3 _ 0 p1x60y9Base.eq p1x60y9.eq)
    (group_add (panels_sound (f:=60) bankProof1 12 1 _ 0 p1x60y12Base.eq p1x60y12.eq)
    (group_add (panels_sound (f:=60) bankProof1 13 1 _ 0 p1x60y13Base.eq p1x60y13.eq)
    (group_add (panels_sound (f:=60) bankProof1 14 1 _ 0 p1x60y14Base.eq p1x60y14.eq)
    (group_add (panels_sound (f:=60) bankProof1 15 3 _ 0 p1x60y15Base.eq p1x60y15.eq)
    (group_add (panels_sound (f:=60) bankProof1 18 1 _ 14 p1x60y18Base.eq p1x60y18.eq)
    (group_add (panels_sound (f:=60) bankProof1 19 3 _ 14 p1x60y19Base.eq p1x60y19.eq)
    (group_add (panels_sound (f:=60) bankProof1 22 1 _ 14 p1x60y22Base.eq p1x60y22.eq)
    (group_add (panels_sound (f:=60) bankProof1 23 2 _ 14 p1x60y23Base.eq p1x60y23.eq)
    (group_add (panels_sound (f:=60) bankProof1 25 4 _ 14 p1x60y25Base.eq p1x60y25.eq)
    (group_add (panels_sound (f:=60) bankProof1 29 3 _ 14 p1x60y29Base.eq p1x60y29.eq)
    (group_add (panels_sound (f:=60) bankProof1 32 4 _ 14 p1x60y32Base.eq p1x60y32.eq)
    (group_add (panels_sound (f:=60) bankProof1 36 4 _ 14 p1x60y36Base.eq p1x60y36.eq)
    (group_add (panels_sound (f:=60) bankProof1 40 4 _ 14 p1x60y40Base.eq p1x60y40.eq)
    (group_add (panels_sound (f:=60) bankProof1 44 5 _ 14 p1x60y44Base.eq p1x60y44.eq)
    (group_add (panels_sound (f:=60) bankProof1 49 6 _ 14 p1x60y49Base.eq p1x60y49.eq)
    (group_add (panels_sound (f:=60) bankProof1 55 7 _ 14 p1x60y55Base.eq p1x60y55.eq)
    (group_add (panels_sound (f:=60) bankProof1 62 9 _ 14 p1x60y62Base.eq p1x60y62.eq)
    (group_add (panels_sound (f:=60) bankProof1 71 15 _ 14 p1x60y71Base.eq p1x60y71.eq)
    (group_add (panels_sound (f:=60) bankProof1 86 36 _ 14 p1x60y86Base.eq p1x60y86.eq)
    (group_end (f:=60) (j:=122) (by decide) 1))))))))))))))))))))))))

theorem rowProof1x61 : rowGroup 1 61 0 di1a61 :=
  (group_add (panels_sound (f:=61) bankProof1 0 1 _ 0 p1x61y0Base.eq p1x61y0.eq)
    (group_add (panels_sound (f:=61) bankProof1 1 7 _ 0 p1x61y1Base.eq p1x61y1.eq)
    (group_add (panels_sound (f:=61) bankProof1 8 1 _ 0 p1x61y8Base.eq p1x61y8.eq)
    (group_add (panels_sound (f:=61) bankProof1 9 3 _ 0 p1x61y9Base.eq p1x61y9.eq)
    (group_add (panels_sound (f:=61) bankProof1 12 1 _ 0 p1x61y12Base.eq p1x61y12.eq)
    (group_add (panels_sound (f:=61) bankProof1 13 1 _ 0 p1x61y13Base.eq p1x61y13.eq)
    (group_add (panels_sound (f:=61) bankProof1 14 1 _ 0 p1x61y14Base.eq p1x61y14.eq)
    (group_add (panels_sound (f:=61) bankProof1 15 3 _ 0 p1x61y15Base.eq p1x61y15.eq)
    (group_add (panels_sound (f:=61) bankProof1 18 1 _ 14 p1x61y18Base.eq p1x61y18.eq)
    (group_add (panels_sound (f:=61) bankProof1 19 3 _ 14 p1x61y19Base.eq p1x61y19.eq)
    (group_add (panels_sound (f:=61) bankProof1 22 1 _ 14 p1x61y22Base.eq p1x61y22.eq)
    (group_add (panels_sound (f:=61) bankProof1 23 1 _ 14 p1x61y23Base.eq p1x61y23.eq)
    (group_add (panels_sound (f:=61) bankProof1 24 1 _ 0 p1x61y24Base.eq p1x61y24.eq)
    (group_add (panels_sound (f:=61) bankProof1 25 1 _ 0 p1x61y25Base.eq p1x61y25.eq)
    (group_add (panels_sound (f:=61) bankProof1 26 3 _ 14 p1x61y26Base.eq p1x61y26.eq)
    (group_add (panels_sound (f:=61) bankProof1 29 2 _ 14 p1x61y29Base.eq p1x61y29.eq)
    (group_add (panels_sound (f:=61) bankProof1 31 3 _ 14 p1x61y31Base.eq p1x61y31.eq)
    (group_add (panels_sound (f:=61) bankProof1 34 3 _ 14 p1x61y34Base.eq p1x61y34.eq)
    (group_add (panels_sound (f:=61) bankProof1 37 3 _ 14 p1x61y37Base.eq p1x61y37.eq)
    (group_add (panels_sound (f:=61) bankProof1 40 3 _ 14 p1x61y40Base.eq p1x61y40.eq)
    (group_add (panels_sound (f:=61) bankProof1 43 4 _ 14 p1x61y43Base.eq p1x61y43.eq)
    (group_add (panels_sound (f:=61) bankProof1 47 5 _ 14 p1x61y47Base.eq p1x61y47.eq)
    (group_add (panels_sound (f:=61) bankProof1 52 6 _ 14 p1x61y52Base.eq p1x61y52.eq)
    (group_add (panels_sound (f:=61) bankProof1 58 10 _ 14 p1x61y58Base.eq p1x61y58.eq)
    (group_add (panels_sound (f:=61) bankProof1 68 56 _ 14 p1x61y68Base.eq p1x61y68.eq)
    (group_end (f:=61) (j:=124) (by decide) 1))))))))))))))))))))))))))

theorem rowProof1x62 : rowGroup 1 62 0 di1a62 :=
  (group_add (panels_sound (f:=62) bankProof1 0 1 _ 0 p1x62y0Base.eq p1x62y0.eq)
    (group_add (panels_sound (f:=62) bankProof1 1 7 _ 0 p1x62y1Base.eq p1x62y1.eq)
    (group_add (panels_sound (f:=62) bankProof1 8 1 _ 0 p1x62y8Base.eq p1x62y8.eq)
    (group_add (panels_sound (f:=62) bankProof1 9 3 _ 0 p1x62y9Base.eq p1x62y9.eq)
    (group_add (panels_sound (f:=62) bankProof1 12 1 _ 0 p1x62y12Base.eq p1x62y12.eq)
    (group_add (panels_sound (f:=62) bankProof1 13 1 _ 0 p1x62y13Base.eq p1x62y13.eq)
    (group_add (panels_sound (f:=62) bankProof1 14 1 _ 0 p1x62y14Base.eq p1x62y14.eq)
    (group_add (panels_sound (f:=62) bankProof1 15 3 _ 0 p1x62y15Base.eq p1x62y15.eq)
    (group_add (panels_sound (f:=62) bankProof1 18 1 _ 15 p1x62y18Base.eq p1x62y18.eq)
    (group_add (panels_sound (f:=62) bankProof1 19 1 _ 15 p1x62y19Base.eq p1x62y19.eq)
    (group_add (panels_sound (f:=62) bankProof1 20 3 _ 15 p1x62y20Base.eq p1x62y20.eq)
    (group_add (panels_sound (f:=62) bankProof1 23 1 _ 15 p1x62y23Base.eq p1x62y23.eq)
    (group_add (panels_sound (f:=62) bankProof1 24 1 _ 0 p1x62y24Base.eq p1x62y24.eq)
    (group_add (panels_sound (f:=62) bankProof1 25 1 _ 0 p1x62y25Base.eq p1x62y25.eq)
    (group_add (panels_sound (f:=62) bankProof1 26 1 _ 0 p1x62y26Base.eq p1x62y26.eq)
    (group_add (panels_sound (f:=62) bankProof1 27 1 _ 0 p1x62y27Base.eq p1x62y27.eq)
    (group_add (panels_sound (f:=62) bankProof1 28 1 _ 14 p1x62y28Base.eq p1x62y28.eq)
    (group_add (panels_sound (f:=62) bankProof1 29 2 _ 14 p1x62y29Base.eq p1x62y29.eq)
    (group_add (panels_sound (f:=62) bankProof1 31 3 _ 14 p1x62y31Base.eq p1x62y31.eq)
    (group_add (panels_sound (f:=62) bankProof1 34 3 _ 14 p1x62y34Base.eq p1x62y34.eq)
    (group_add (panels_sound (f:=62) bankProof1 37 4 _ 14 p1x62y37Base.eq p1x62y37.eq)
    (group_add (panels_sound (f:=62) bankProof1 41 7 _ 14 p1x62y41Base.eq p1x62y41.eq)
    (group_add (panels_sound (f:=62) bankProof1 48 78 _ 14 p1x62y48Base.eq p1x62y48.eq)
    (group_end (f:=62) (j:=126) (by decide) 1))))))))))))))))))))))))

theorem rowProof1x63 : rowGroup 1 63 0 di1a63 :=
  (group_add (panels_sound (f:=63) bankProof1 0 1 _ 0 p1x63y0Base.eq p1x63y0.eq)
    (group_add (panels_sound (f:=63) bankProof1 1 7 _ 0 p1x63y1Base.eq p1x63y1.eq)
    (group_add (panels_sound (f:=63) bankProof1 8 1 _ 0 p1x63y8Base.eq p1x63y8.eq)
    (group_add (panels_sound (f:=63) bankProof1 9 3 _ 0 p1x63y9Base.eq p1x63y9.eq)
    (group_add (panels_sound (f:=63) bankProof1 12 1 _ 0 p1x63y12Base.eq p1x63y12.eq)
    (group_add (panels_sound (f:=63) bankProof1 13 1 _ 0 p1x63y13Base.eq p1x63y13.eq)
    (group_add (panels_sound (f:=63) bankProof1 14 1 _ 0 p1x63y14Base.eq p1x63y14.eq)
    (group_add (panels_sound (f:=63) bankProof1 15 3 _ 0 p1x63y15Base.eq p1x63y15.eq)
    (group_add (panels_sound (f:=63) bankProof1 18 1 _ 0 p1x63y18Base.eq p1x63y18.eq)
    (group_add (panels_sound (f:=63) bankProof1 19 3 _ 0 p1x63y19Base.eq p1x63y19.eq)
    (group_add (panels_sound (f:=63) bankProof1 22 1 _ 0 p1x63y22Base.eq p1x63y22.eq)
    (group_add (panels_sound (f:=63) bankProof1 23 105 _ 0 p1x63y23Base.eq p1x63y23.eq)
    (group_end (f:=63) (j:=128) (by decide) 1)))))))))))))

theorem rowProof1x64 : rowGroup 1 64 0 di1a64 :=
  (group_add (panels_sound (f:=64) bankProof1 0 130 _ 0 p1x64y0Base.eq p1x64y0.eq)
    (group_end (f:=64) (j:=130) (by decide) 1))

theorem marketProof1Row60 : sweepBank 1 60 [di1a60,di1a61,di1a62,di1a63,di1a64] :=
  (sweep_add rowProof1x60
    (sweep_add rowProof1x61
    (sweep_add rowProof1x62
    (sweep_add rowProof1x63
    (sweep_add rowProof1x64
    (sweep_end (r:=1) (f:=65) (by decide)))))))

theorem marketProof1Row45 : sweepBank 1 45 [di1a45,di1a46,di1a47,di1a48,di1a49,di1a50,di1a51,di1a52,di1a53,di1a54,di1a55,di1a56,di1a57,di1a58,di1a59,di1a60,di1a61,di1a62,di1a63,di1a64] :=
  (sweep_add rowProof1x45
    (sweep_add rowProof1x46
    (sweep_add rowProof1x47
    (sweep_add rowProof1x48
    (sweep_add rowProof1x49
    (sweep_add rowProof1x50
    (sweep_add rowProof1x51
    (sweep_add rowProof1x52
    (sweep_add rowProof1x53
    (sweep_add rowProof1x54
    (sweep_add rowProof1x55
    (sweep_add rowProof1x56
    (sweep_add rowProof1x57
    (sweep_add rowProof1x58
    (sweep_add rowProof1x59
    marketProof1Row60)))))))))))))))

theorem marketProof1Row30 : sweepBank 1 30 [di1a30,di1a31,di1a32,di1a33,di1a34,di1a35,di1a36,di1a37,di1a38,di1a39,di1a40,di1a41,di1a42,di1a43,di1a44,di1a45,di1a46,di1a47,di1a48,di1a49,di1a50,di1a51,di1a52,di1a53,di1a54,di1a55,di1a56,di1a57,di1a58,di1a59,di1a60,di1a61,di1a62,di1a63,di1a64] :=
  (sweep_add rowProof1x30
    (sweep_add rowProof1x31
    (sweep_add rowProof1x32
    (sweep_add rowProof1x33
    (sweep_add rowProof1x34
    (sweep_add rowProof1x35
    (sweep_add rowProof1x36
    (sweep_add rowProof1x37
    (sweep_add rowProof1x38
    (sweep_add rowProof1x39
    (sweep_add rowProof1x40
    (sweep_add rowProof1x41
    (sweep_add rowProof1x42
    (sweep_add rowProof1x43
    (sweep_add rowProof1x44
    marketProof1Row45)))))))))))))))

theorem marketProof1Row15 : sweepBank 1 15 [di1a15,di1a16,di1a17,di1a18,di1a19,di1a20,di1a21,di1a22,di1a23,di1a24,di1a25,di1a26,di1a27,di1a28,di1a29,di1a30,di1a31,di1a32,di1a33,di1a34,di1a35,di1a36,di1a37,di1a38,di1a39,di1a40,di1a41,di1a42,di1a43,di1a44,di1a45,di1a46,di1a47,di1a48,di1a49,di1a50,di1a51,di1a52,di1a53,di1a54,di1a55,di1a56,di1a57,di1a58,di1a59,di1a60,di1a61,di1a62,di1a63,di1a64] :=
  (sweep_add rowProof1x15
    (sweep_add rowProof1x16
    (sweep_add rowProof1x17
    (sweep_add rowProof1x18
    (sweep_add rowProof1x19
    (sweep_add rowProof1x20
    (sweep_add rowProof1x21
    (sweep_add rowProof1x22
    (sweep_add rowProof1x23
    (sweep_add rowProof1x24
    (sweep_add rowProof1x25
    (sweep_add rowProof1x26
    (sweep_add rowProof1x27
    (sweep_add rowProof1x28
    (sweep_add rowProof1x29
    marketProof1Row30)))))))))))))))

theorem marketProof1 : sweepBank 1 0 library1 :=
  (sweep_add rowProof1x0
    (sweep_add rowProof1x1
    (sweep_add rowProof1x2
    (sweep_add rowProof1x3
    (sweep_add rowProof1x4
    (sweep_add rowProof1x5
    (sweep_add rowProof1x6
    (sweep_add rowProof1x7
    (sweep_add rowProof1x8
    (sweep_add rowProof1x9
    (sweep_add rowProof1x10
    (sweep_add rowProof1x11
    (sweep_add rowProof1x12
    (sweep_add rowProof1x13
    (sweep_add rowProof1x14
    marketProof1Row15)))))))))))))))

end OrderTriple.Witness
