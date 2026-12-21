import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Inv2
/-
SPDX-License-Identifier: Apache-2.0

Coverage certificates for inventory 2. The adjacent ranges meet exactly.
-/

namespace OrderTriple.Witness
open Packed

theorem stockProof2 : rangeStock 2 (firstKey 2) (lastKey 2) crops2 :=
  (stock_cons (stock_checked 2 26388279066624 26388279099520 _ 5 12 c2z0Base.eq c2z0.eq)
    (stock_cons (stock_checked 2 26388279099520 26388295647232 _ 9 12 c2z1Base.eq c2z1.eq)
    (stock_cons (stock_checked 2 26388295647232 26663156974464 _ 9 12 c2z2Base.eq c2z2.eq)
    (stock_cons (stock_checked 2 26663156974464 26938035044352 _ 9 12 c2z3Base.eq c2z3.eq)
    (stock_cons (stock_checked 2 26938035044352 28449863368704 _ 10 12 c2z4Base.eq c2z4.eq)
    (stock_cons (stock_checked 2 28449863368704 35184372154496 _ 7 12 c2z5Base.eq c2z5.eq)
    (stock_cons (stock_checked 2 35184372154496 35184388833280 _ 9 12 c2z6Base.eq c2z6.eq)
    (stock_cons (stock_checked 2 35184388833280 35321818841088 _ 8 12 c2z7Base.eq c2z7.eq)
    (stock_cons (stock_checked 2 35321818841088 35734127935488 _ 9 12 c2z8Base.eq c2z8.eq)
    (stock_cons (stock_checked 2 35734127935488 43980465111296 _ 10 12 c2z9Base.eq c2z9.eq)
    (stock_cons (stock_checked 2 43980465111296 43980466454528 _ 6 12 c2z10Base.eq c2z10.eq)
    (stock_cons (stock_checked 2 43980466454528 44117907079168 _ 9 12 c2z11Base.eq c2z11.eq)
    (stock_cons (stock_checked 2 44117907079168 44530221514752 _ 9 12 c2z12Base.eq c2z12.eq)
    (stock_cons (stock_checked 2 44530221514752 45629733076992 _ 9 12 c2z13Base.eq c2z13.eq)
    (stock_cons (stock_checked 2 45629733076992 52776561115136 _ 8 12 c2z14Base.eq c2z14.eq)
    (stock_cons (stock_checked 2 52776561115136 53188875026432 _ 10 12 c2z15Base.eq c2z15.eq)
    (stock_cons (stock_checked 2 53188875026432 54013509402624 _ 9 12 c2z16Base.eq c2z16.eq)
    (stock_cons (stock_checked 2 54013509402624 61572662231040 _ 9 12 c2z17Base.eq c2z17.eq)
    (stock_cons (stock_checked 2 61572662231040 62122408935424 _ 9 12 c2z18Base.eq c2z18.eq)
    (stock_cons (stock_checked 2 62122408935424 70368744341504 _ 9 12 c2z19Base.eq c2z19.eq)
    (stock_cons (stock_checked 2 70368744341504 70918500220928 _ 10 12 c2z20Base.eq c2z20.eq)
    (stock_cons (stock_checked 2 70918500220928 79164840509440 _ 9 12 c2z21Base.eq c2z21.eq)
    (stock_cons (stock_checked 2 79164840509440 80539226734592 _ 10 12 c2z22Base.eq c2z22.eq)
    (stock_cons (stock_checked 2 80539226734592 88235810160640 _ 9 12 c2z23Base.eq c2z23.eq)
    (stock_cons (stock_checked 2 88235810160640 96757026127872 _ 9 12 c2z24Base.eq c2z24.eq)
    (stock_cons (stock_checked 2 96757026127872 97719096573952 _ 9 12 c2z25Base.eq c2z25.eq)
    (stock_cons (stock_checked 2 97719096573952 106790067240960 _ 10 12 c2z26Base.eq c2z26.eq)
    (stock_cons (stock_checked 2 106790067240960 115311282061312 _ 9 12 c2z27Base.eq c2z27.eq)
    (stock_cons (stock_checked 2 115311282061312 132078834352128 _ 10 12 c2z28Base.eq c2z28.eq)
    (stock_cons (stock_checked 2 132078834352128 149945898237952 _ 10 12 c2z29Base.eq c2z29.eq)
    (stock_cons (stock_checked 2 149945898237952 184717953564672 _ 10 12 c2z30Base.eq c2z30.eq)
    (stock_cons (stock_checked 2 184717953564672 265257180200960 _ 10 12 c2z31Base.eq c2z31.eq)
    (stock_single (stock_checked 2 265257180200960 501377302265856 _ 9 10 c2z32Base.eq c2z32.eq))))))))))))))))))))))))))))))))))

theorem bankProof2Row45 : bank 2 45 [b2x45.val,b2x46.val,b2x47.val,b2x48.val,b2x49.val,b2x50.val,b2x51.val,b2x52.val,b2x53.val,b2x54.val,b2x55.val,b2x56.val] :=
  (bank_add (stored_bucket (d:=45) stockProof2 b2x45.eq)
    (bank_add (stored_bucket (d:=46) stockProof2 b2x46.eq)
    (bank_add (stored_bucket (d:=47) stockProof2 b2x47.eq)
    (bank_add (stored_bucket (d:=48) stockProof2 b2x48.eq)
    (bank_add (stored_bucket (d:=49) stockProof2 b2x49.eq)
    (bank_add (stored_bucket (d:=50) stockProof2 b2x50.eq)
    (bank_add (stored_bucket (d:=51) stockProof2 b2x51.eq)
    (bank_add (stored_bucket (d:=52) stockProof2 b2x52.eq)
    (bank_add (stored_bucket (d:=53) stockProof2 b2x53.eq)
    (bank_add (stored_bucket (d:=54) stockProof2 b2x54.eq)
    (bank_add (stored_bucket (d:=55) stockProof2 b2x55.eq)
    (bank_add (stored_bucket (d:=56) stockProof2 b2x56.eq)
    (bank_end (r:=2) (d:=57) (by decide))))))))))))))

theorem bankProof2Row30 : bank 2 30 [b2x30.val,b2x31.val,b2x32.val,b2x33.val,b2x34.val,b2x35.val,b2x36.val,b2x37.val,b2x38.val,b2x39.val,b2x40.val,b2x41.val,b2x42.val,b2x43.val,b2x44.val,b2x45.val,b2x46.val,b2x47.val,b2x48.val,b2x49.val,b2x50.val,b2x51.val,b2x52.val,b2x53.val,b2x54.val,b2x55.val,b2x56.val] :=
  (bank_add (stored_bucket (d:=30) stockProof2 b2x30.eq)
    (bank_add (stored_bucket (d:=31) stockProof2 b2x31.eq)
    (bank_add (stored_bucket (d:=32) stockProof2 b2x32.eq)
    (bank_add (stored_bucket (d:=33) stockProof2 b2x33.eq)
    (bank_add (stored_bucket (d:=34) stockProof2 b2x34.eq)
    (bank_add (stored_bucket (d:=35) stockProof2 b2x35.eq)
    (bank_add (stored_bucket (d:=36) stockProof2 b2x36.eq)
    (bank_add (stored_bucket (d:=37) stockProof2 b2x37.eq)
    (bank_add (stored_bucket (d:=38) stockProof2 b2x38.eq)
    (bank_add (stored_bucket (d:=39) stockProof2 b2x39.eq)
    (bank_add (stored_bucket (d:=40) stockProof2 b2x40.eq)
    (bank_add (stored_bucket (d:=41) stockProof2 b2x41.eq)
    (bank_add (stored_bucket (d:=42) stockProof2 b2x42.eq)
    (bank_add (stored_bucket (d:=43) stockProof2 b2x43.eq)
    (bank_add (stored_bucket (d:=44) stockProof2 b2x44.eq)
    bankProof2Row45)))))))))))))))

theorem bankProof2Row15 : bank 2 15 [b2x15.val,b2x16.val,b2x17.val,b2x18.val,b2x19.val,b2x20.val,b2x21.val,b2x22.val,b2x23.val,b2x24.val,b2x25.val,b2x26.val,b2x27.val,b2x28.val,b2x29.val,b2x30.val,b2x31.val,b2x32.val,b2x33.val,b2x34.val,b2x35.val,b2x36.val,b2x37.val,b2x38.val,b2x39.val,b2x40.val,b2x41.val,b2x42.val,b2x43.val,b2x44.val,b2x45.val,b2x46.val,b2x47.val,b2x48.val,b2x49.val,b2x50.val,b2x51.val,b2x52.val,b2x53.val,b2x54.val,b2x55.val,b2x56.val] :=
  (bank_add (stored_bucket (d:=15) stockProof2 b2x15.eq)
    (bank_add (stored_bucket (d:=16) stockProof2 b2x16.eq)
    (bank_add (stored_bucket (d:=17) stockProof2 b2x17.eq)
    (bank_add (stored_bucket (d:=18) stockProof2 b2x18.eq)
    (bank_add (stored_bucket (d:=19) stockProof2 b2x19.eq)
    (bank_add (stored_bucket (d:=20) stockProof2 b2x20.eq)
    (bank_add (stored_bucket (d:=21) stockProof2 b2x21.eq)
    (bank_add (stored_bucket (d:=22) stockProof2 b2x22.eq)
    (bank_add (stored_bucket (d:=23) stockProof2 b2x23.eq)
    (bank_add (stored_bucket (d:=24) stockProof2 b2x24.eq)
    (bank_add (stored_bucket (d:=25) stockProof2 b2x25.eq)
    (bank_add (stored_bucket (d:=26) stockProof2 b2x26.eq)
    (bank_add (stored_bucket (d:=27) stockProof2 b2x27.eq)
    (bank_add (stored_bucket (d:=28) stockProof2 b2x28.eq)
    (bank_add (stored_bucket (d:=29) stockProof2 b2x29.eq)
    bankProof2Row30)))))))))))))))

theorem bankProof2 : bank 2 0 bank2 :=
  (bank_add (stored_bucket (d:=0) stockProof2 b2x0.eq)
    (bank_add (stored_bucket (d:=1) stockProof2 b2x1.eq)
    (bank_add (stored_bucket (d:=2) stockProof2 b2x2.eq)
    (bank_add (stored_bucket (d:=3) stockProof2 b2x3.eq)
    (bank_add (stored_bucket (d:=4) stockProof2 b2x4.eq)
    (bank_add (stored_bucket (d:=5) stockProof2 b2x5.eq)
    (bank_add (stored_bucket (d:=6) stockProof2 b2x6.eq)
    (bank_add (stored_bucket (d:=7) stockProof2 b2x7.eq)
    (bank_add (stored_bucket (d:=8) stockProof2 b2x8.eq)
    (bank_add (stored_bucket (d:=9) stockProof2 b2x9.eq)
    (bank_add (stored_bucket (d:=10) stockProof2 b2x10.eq)
    (bank_add (stored_bucket (d:=11) stockProof2 b2x11.eq)
    (bank_add (stored_bucket (d:=12) stockProof2 b2x12.eq)
    (bank_add (stored_bucket (d:=13) stockProof2 b2x13.eq)
    (bank_add (stored_bucket (d:=14) stockProof2 b2x14.eq)
    bankProof2Row15)))))))))))))))

theorem rowProof2x0 : rowGroup 2 0 0 di2a0 :=
  (group_add (panels_sound (f:=0) bankProof2 0 2 _ 0 p2x0y0Base.eq p2x0y0.eq)
    (group_end (f:=0) (j:=2) (by decide) 2))

theorem rowProof2x1 : rowGroup 2 1 0 di2a1 :=
  (group_add (panels_sound (f:=1) bankProof2 0 4 _ 0 p2x1y0Base.eq p2x1y0.eq)
    (group_end (f:=1) (j:=4) (by decide) 2))

theorem rowProof2x2 : rowGroup 2 2 0 di2a2 :=
  (group_add (panels_sound (f:=2) bankProof2 0 6 _ 0 p2x2y0Base.eq p2x2y0.eq)
    (group_end (f:=2) (j:=6) (by decide) 2))

theorem rowProof2x3 : rowGroup 2 3 0 di2a3 :=
  (group_add (panels_sound (f:=3) bankProof2 0 8 _ 0 p2x3y0Base.eq p2x3y0.eq)
    (group_end (f:=3) (j:=8) (by decide) 2))

theorem rowProof2x4 : rowGroup 2 4 0 di2a4 :=
  (group_add (panels_sound (f:=4) bankProof2 0 10 _ 0 p2x4y0Base.eq p2x4y0.eq)
    (group_end (f:=4) (j:=10) (by decide) 2))

theorem rowProof2x5 : rowGroup 2 5 0 di2a5 :=
  (group_add (panels_sound (f:=5) bankProof2 0 12 _ 0 p2x5y0Base.eq p2x5y0.eq)
    (group_end (f:=5) (j:=12) (by decide) 2))

theorem rowProof2x6 : rowGroup 2 6 0 di2a6 :=
  (group_add (panels_sound (f:=6) bankProof2 0 14 _ 0 p2x6y0Base.eq p2x6y0.eq)
    (group_end (f:=6) (j:=14) (by decide) 2))

theorem rowProof2x7 : rowGroup 2 7 0 di2a7 :=
  (group_add (panels_sound (f:=7) bankProof2 0 16 _ 1 p2x7y0Base.eq p2x7y0.eq)
    (group_end (f:=7) (j:=16) (by decide) 2))

theorem rowProof2x8 : rowGroup 2 8 0 di2a8 :=
  (group_add (panels_sound (f:=8) bankProof2 0 18 _ 1 p2x8y0Base.eq p2x8y0.eq)
    (group_end (f:=8) (j:=18) (by decide) 2))

theorem rowProof2x9 : rowGroup 2 9 0 di2a9 :=
  (group_add (panels_sound (f:=9) bankProof2 0 20 _ 2 p2x9y0Base.eq p2x9y0.eq)
    (group_end (f:=9) (j:=20) (by decide) 2))

theorem rowProof2x10 : rowGroup 2 10 0 di2a10 :=
  (group_add (panels_sound (f:=10) bankProof2 0 22 _ 3 p2x10y0Base.eq p2x10y0.eq)
    (group_end (f:=10) (j:=22) (by decide) 2))

theorem rowProof2x11 : rowGroup 2 11 0 di2a11 :=
  (group_add (panels_sound (f:=11) bankProof2 0 24 _ 3 p2x11y0Base.eq p2x11y0.eq)
    (group_end (f:=11) (j:=24) (by decide) 2))

theorem rowProof2x12 : rowGroup 2 12 0 di2a12 :=
  (group_add (panels_sound (f:=12) bankProof2 0 26 _ 3 p2x12y0Base.eq p2x12y0.eq)
    (group_end (f:=12) (j:=26) (by decide) 2))

theorem rowProof2x13 : rowGroup 2 13 0 di2a13 :=
  (group_add (panels_sound (f:=13) bankProof2 0 28 _ 4 p2x13y0Base.eq p2x13y0.eq)
    (group_end (f:=13) (j:=28) (by decide) 2))

theorem rowProof2x14 : rowGroup 2 14 0 di2a14 :=
  (group_add (panels_sound (f:=14) bankProof2 0 30 _ 4 p2x14y0Base.eq p2x14y0.eq)
    (group_end (f:=14) (j:=30) (by decide) 2))

theorem rowProof2x15 : rowGroup 2 15 0 di2a15 :=
  (group_add (panels_sound (f:=15) bankProof2 0 32 _ 5 p2x15y0Base.eq p2x15y0.eq)
    (group_end (f:=15) (j:=32) (by decide) 2))

theorem rowProof2x16 : rowGroup 2 16 0 di2a16 :=
  (group_add (panels_sound (f:=16) bankProof2 0 34 _ 5 p2x16y0Base.eq p2x16y0.eq)
    (group_end (f:=16) (j:=34) (by decide) 2))

theorem rowProof2x17 : rowGroup 2 17 0 di2a17 :=
  (group_add (panels_sound (f:=17) bankProof2 0 36 _ 5 p2x17y0Base.eq p2x17y0.eq)
    (group_end (f:=17) (j:=36) (by decide) 2))

theorem rowProof2x18 : rowGroup 2 18 0 di2a18 :=
  (group_add (panels_sound (f:=18) bankProof2 0 38 _ 6 p2x18y0Base.eq p2x18y0.eq)
    (group_end (f:=18) (j:=38) (by decide) 2))

theorem rowProof2x19 : rowGroup 2 19 0 di2a19 :=
  (group_add (panels_sound (f:=19) bankProof2 0 40 _ 6 p2x19y0Base.eq p2x19y0.eq)
    (group_end (f:=19) (j:=40) (by decide) 2))

theorem rowProof2x20 : rowGroup 2 20 0 di2a20 :=
  (group_add (panels_sound (f:=20) bankProof2 0 42 _ 7 p2x20y0Base.eq p2x20y0.eq)
    (group_end (f:=20) (j:=42) (by decide) 2))

theorem rowProof2x21 : rowGroup 2 21 0 di2a21 :=
  (group_add (panels_sound (f:=21) bankProof2 0 44 _ 7 p2x21y0Base.eq p2x21y0.eq)
    (group_end (f:=21) (j:=44) (by decide) 2))

theorem rowProof2x22 : rowGroup 2 22 0 di2a22 :=
  (group_add (panels_sound (f:=22) bankProof2 0 46 _ 7 p2x22y0Base.eq p2x22y0.eq)
    (group_end (f:=22) (j:=46) (by decide) 2))

theorem rowProof2x23 : rowGroup 2 23 0 di2a23 :=
  (group_add (panels_sound (f:=23) bankProof2 0 48 _ 8 p2x23y0Base.eq p2x23y0.eq)
    (group_end (f:=23) (j:=48) (by decide) 2))

theorem rowProof2x24 : rowGroup 2 24 0 di2a24 :=
  (group_add (panels_sound (f:=24) bankProof2 0 50 _ 8 p2x24y0Base.eq p2x24y0.eq)
    (group_end (f:=24) (j:=50) (by decide) 2))

theorem rowProof2x25 : rowGroup 2 25 0 di2a25 :=
  (group_add (panels_sound (f:=25) bankProof2 0 52 _ 8 p2x25y0Base.eq p2x25y0.eq)
    (group_end (f:=25) (j:=52) (by decide) 2))

theorem rowProof2x26 : rowGroup 2 26 0 di2a26 :=
  (group_add (panels_sound (f:=26) bankProof2 0 54 _ 9 p2x26y0Base.eq p2x26y0.eq)
    (group_end (f:=26) (j:=54) (by decide) 2))

theorem rowProof2x27 : rowGroup 2 27 0 di2a27 :=
  (group_add (panels_sound (f:=27) bankProof2 0 56 _ 9 p2x27y0Base.eq p2x27y0.eq)
    (group_end (f:=27) (j:=56) (by decide) 2))

theorem rowProof2x28 : rowGroup 2 28 0 di2a28 :=
  (group_add (panels_sound (f:=28) bankProof2 0 58 _ 9 p2x28y0Base.eq p2x28y0.eq)
    (group_end (f:=28) (j:=58) (by decide) 2))

theorem rowProof2x29 : rowGroup 2 29 0 di2a29 :=
  (group_add (panels_sound (f:=29) bankProof2 0 60 _ 10 p2x29y0Base.eq p2x29y0.eq)
    (group_end (f:=29) (j:=60) (by decide) 2))

theorem rowProof2x30 : rowGroup 2 30 0 di2a30 :=
  (group_add (panels_sound (f:=30) bankProof2 0 62 _ 10 p2x30y0Base.eq p2x30y0.eq)
    (group_end (f:=30) (j:=62) (by decide) 2))

theorem rowProof2x31 : rowGroup 2 31 0 di2a31 :=
  (group_add (panels_sound (f:=31) bankProof2 0 64 _ 10 p2x31y0Base.eq p2x31y0.eq)
    (group_end (f:=31) (j:=64) (by decide) 2))

theorem rowProof2x32 : rowGroup 2 32 0 di2a32 :=
  (group_add (panels_sound (f:=32) bankProof2 0 66 _ 11 p2x32y0Base.eq p2x32y0.eq)
    (group_end (f:=32) (j:=66) (by decide) 2))

theorem rowProof2x33 : rowGroup 2 33 0 di2a33 :=
  (group_add (panels_sound (f:=33) bankProof2 0 68 _ 11 p2x33y0Base.eq p2x33y0.eq)
    (group_end (f:=33) (j:=68) (by decide) 2))

theorem rowProof2x34 : rowGroup 2 34 0 di2a34 :=
  (group_add (panels_sound (f:=34) bankProof2 0 70 _ 12 p2x34y0Base.eq p2x34y0.eq)
    (group_end (f:=34) (j:=70) (by decide) 2))

theorem rowProof2x35 : rowGroup 2 35 0 di2a35 :=
  (group_add (panels_sound (f:=35) bankProof2 0 72 _ 12 p2x35y0Base.eq p2x35y0.eq)
    (group_end (f:=35) (j:=72) (by decide) 2))

theorem rowProof2x36 : rowGroup 2 36 0 di2a36 :=
  (group_add (panels_sound (f:=36) bankProof2 0 74 _ 12 p2x36y0Base.eq p2x36y0.eq)
    (group_end (f:=36) (j:=74) (by decide) 2))

theorem rowProof2x37 : rowGroup 2 37 0 di2a37 :=
  (group_add (panels_sound (f:=37) bankProof2 0 76 _ 13 p2x37y0Base.eq p2x37y0.eq)
    (group_end (f:=37) (j:=76) (by decide) 2))

theorem rowProof2x38 : rowGroup 2 38 0 di2a38 :=
  (group_add (panels_sound (f:=38) bankProof2 0 78 _ 13 p2x38y0Base.eq p2x38y0.eq)
    (group_end (f:=38) (j:=78) (by decide) 2))

theorem rowProof2x39 : rowGroup 2 39 0 di2a39 :=
  (group_add (panels_sound (f:=39) bankProof2 0 80 _ 13 p2x39y0Base.eq p2x39y0.eq)
    (group_end (f:=39) (j:=80) (by decide) 2))

theorem rowProof2x40 : rowGroup 2 40 0 di2a40 :=
  (group_add (panels_sound (f:=40) bankProof2 0 82 _ 14 p2x40y0Base.eq p2x40y0.eq)
    (group_end (f:=40) (j:=82) (by decide) 2))

theorem rowProof2x41 : rowGroup 2 41 0 di2a41 :=
  (group_add (panels_sound (f:=41) bankProof2 0 84 _ 14 p2x41y0Base.eq p2x41y0.eq)
    (group_end (f:=41) (j:=84) (by decide) 2))

theorem rowProof2x42 : rowGroup 2 42 0 di2a42 :=
  (group_add (panels_sound (f:=42) bankProof2 0 86 _ 14 p2x42y0Base.eq p2x42y0.eq)
    (group_end (f:=42) (j:=86) (by decide) 2))

theorem rowProof2x43 : rowGroup 2 43 0 di2a43 :=
  (group_add (panels_sound (f:=43) bankProof2 0 86 _ 14 p2x43y0Base.eq p2x43y0.eq)
    (group_add (panels_sound (f:=43) bankProof2 86 2 _ 11 p2x43y86Base.eq p2x43y86.eq)
    (group_end (f:=43) (j:=88) (by decide) 2)))

theorem rowProof2x44 : rowGroup 2 44 0 di2a44 :=
  (group_add (panels_sound (f:=44) bankProof2 0 53 _ 14 p2x44y0Base.eq p2x44y0.eq)
    (group_add (panels_sound (f:=44) bankProof2 53 37 _ 13 p2x44y53Base.eq p2x44y53.eq)
    (group_end (f:=44) (j:=90) (by decide) 2)))

theorem rowProof2x45 : rowGroup 2 45 0 di2a45 :=
  (group_add (panels_sound (f:=45) bankProof2 0 40 _ 14 p2x45y0Base.eq p2x45y0.eq)
    (group_add (panels_sound (f:=45) bankProof2 40 52 _ 14 p2x45y40Base.eq p2x45y40.eq)
    (group_end (f:=45) (j:=92) (by decide) 2)))

theorem rowProof2x46 : rowGroup 2 46 0 di2a46 :=
  (group_add (panels_sound (f:=46) bankProof2 0 31 _ 14 p2x46y0Base.eq p2x46y0.eq)
    (group_add (panels_sound (f:=46) bankProof2 31 50 _ 14 p2x46y31Base.eq p2x46y31.eq)
    (group_add (panels_sound (f:=46) bankProof2 81 13 _ 12 p2x46y81Base.eq p2x46y81.eq)
    (group_end (f:=46) (j:=94) (by decide) 2))))

theorem rowProof2x47 : rowGroup 2 47 0 di2a47 :=
  (group_add (panels_sound (f:=47) bankProof2 0 25 _ 14 p2x47y0Base.eq p2x47y0.eq)
    (group_add (panels_sound (f:=47) bankProof2 25 27 _ 14 p2x47y25Base.eq p2x47y25.eq)
    (group_add (panels_sound (f:=47) bankProof2 52 44 _ 14 p2x47y52Base.eq p2x47y52.eq)
    (group_end (f:=47) (j:=96) (by decide) 2))))

theorem rowProof2x48 : rowGroup 2 48 0 di2a48 :=
  (group_add (panels_sound (f:=48) bankProof2 0 21 _ 14 p2x48y0Base.eq p2x48y0.eq)
    (group_add (panels_sound (f:=48) bankProof2 21 18 _ 14 p2x48y21Base.eq p2x48y21.eq)
    (group_add (panels_sound (f:=48) bankProof2 39 30 _ 14 p2x48y39Base.eq p2x48y39.eq)
    (group_add (panels_sound (f:=48) bankProof2 69 29 _ 14 p2x48y69Base.eq p2x48y69.eq)
    (group_end (f:=48) (j:=98) (by decide) 2)))))

theorem rowProof2x49 : rowGroup 2 49 0 di2a49 :=
  (group_add (panels_sound (f:=49) bankProof2 0 18 _ 14 p2x49y0Base.eq p2x49y0.eq)
    (group_add (panels_sound (f:=49) bankProof2 18 13 _ 14 p2x49y18Base.eq p2x49y18.eq)
    (group_add (panels_sound (f:=49) bankProof2 31 17 _ 14 p2x49y31Base.eq p2x49y31.eq)
    (group_add (panels_sound (f:=49) bankProof2 48 28 _ 14 p2x49y48Base.eq p2x49y48.eq)
    (group_add (panels_sound (f:=49) bankProof2 76 24 _ 14 p2x49y76Base.eq p2x49y76.eq)
    (group_end (f:=49) (j:=100) (by decide) 2))))))

theorem rowProof2x50 : rowGroup 2 50 0 di2a50 :=
  (group_add (panels_sound (f:=50) bankProof2 0 15 _ 14 p2x50y0Base.eq p2x50y0.eq)
    (group_add (panels_sound (f:=50) bankProof2 15 10 _ 14 p2x50y15Base.eq p2x50y15.eq)
    (group_add (panels_sound (f:=50) bankProof2 25 11 _ 14 p2x50y25Base.eq p2x50y25.eq)
    (group_add (panels_sound (f:=50) bankProof2 36 15 _ 14 p2x50y36Base.eq p2x50y36.eq)
    (group_add (panels_sound (f:=50) bankProof2 51 24 _ 14 p2x50y51Base.eq p2x50y51.eq)
    (group_add (panels_sound (f:=50) bankProof2 75 27 _ 14 p2x50y75Base.eq p2x50y75.eq)
    (group_end (f:=50) (j:=102) (by decide) 2)))))))

theorem rowProof2x51 : rowGroup 2 51 0 di2a51 :=
  (group_add (panels_sound (f:=51) bankProof2 0 13 _ 14 p2x51y0Base.eq p2x51y0.eq)
    (group_add (panels_sound (f:=51) bankProof2 13 8 _ 14 p2x51y13Base.eq p2x51y13.eq)
    (group_add (panels_sound (f:=51) bankProof2 21 8 _ 14 p2x51y21Base.eq p2x51y21.eq)
    (group_add (panels_sound (f:=51) bankProof2 29 9 _ 14 p2x51y29Base.eq p2x51y29.eq)
    (group_add (panels_sound (f:=51) bankProof2 38 12 _ 14 p2x51y38Base.eq p2x51y38.eq)
    (group_add (panels_sound (f:=51) bankProof2 50 16 _ 14 p2x51y50Base.eq p2x51y50.eq)
    (group_add (panels_sound (f:=51) bankProof2 66 36 _ 14 p2x51y66Base.eq p2x51y66.eq)
    (group_add (panels_sound (f:=51) bankProof2 102 2 _ 13 p2x51y102Base.eq p2x51y102.eq)
    (group_end (f:=51) (j:=104) (by decide) 2)))))))))

theorem rowProof2x52 : rowGroup 2 52 0 di2a52 :=
  (group_add (panels_sound (f:=52) bankProof2 0 7 _ 0 p2x52y0Base.eq p2x52y0.eq)
    (group_add (panels_sound (f:=52) bankProof2 7 1 _ 0 p2x52y7Base.eq p2x52y7.eq)
    (group_add (panels_sound (f:=52) bankProof2 8 6 _ 14 p2x52y8Base.eq p2x52y8.eq)
    (group_add (panels_sound (f:=52) bankProof2 14 6 _ 14 p2x52y14Base.eq p2x52y14.eq)
    (group_add (panels_sound (f:=52) bankProof2 20 6 _ 14 p2x52y20Base.eq p2x52y20.eq)
    (group_add (panels_sound (f:=52) bankProof2 26 7 _ 14 p2x52y26Base.eq p2x52y26.eq)
    (group_add (panels_sound (f:=52) bankProof2 33 8 _ 14 p2x52y33Base.eq p2x52y33.eq)
    (group_add (panels_sound (f:=52) bankProof2 41 10 _ 14 p2x52y41Base.eq p2x52y41.eq)
    (group_add (panels_sound (f:=52) bankProof2 51 14 _ 14 p2x52y51Base.eq p2x52y51.eq)
    (group_add (panels_sound (f:=52) bankProof2 65 41 _ 14 p2x52y65Base.eq p2x52y65.eq)
    (group_end (f:=52) (j:=106) (by decide) 2)))))))))))

theorem rowProof2x53 : rowGroup 2 53 0 di2a53 :=
  (group_add (panels_sound (f:=53) bankProof2 0 7 _ 0 p2x53y0Base.eq p2x53y0.eq)
    (group_add (panels_sound (f:=53) bankProof2 7 1 _ 0 p2x53y7Base.eq p2x53y7.eq)
    (group_add (panels_sound (f:=53) bankProof2 8 1 _ 0 p2x53y8Base.eq p2x53y8.eq)
    (group_add (panels_sound (f:=53) bankProof2 9 1 _ 0 p2x53y9Base.eq p2x53y9.eq)
    (group_add (panels_sound (f:=53) bankProof2 10 5 _ 14 p2x53y10Base.eq p2x53y10.eq)
    (group_add (panels_sound (f:=53) bankProof2 15 5 _ 14 p2x53y15Base.eq p2x53y15.eq)
    (group_add (panels_sound (f:=53) bankProof2 20 5 _ 14 p2x53y20Base.eq p2x53y20.eq)
    (group_add (panels_sound (f:=53) bankProof2 25 5 _ 14 p2x53y25Base.eq p2x53y25.eq)
    (group_add (panels_sound (f:=53) bankProof2 30 6 _ 14 p2x53y30Base.eq p2x53y30.eq)
    (group_add (panels_sound (f:=53) bankProof2 36 6 _ 14 p2x53y36Base.eq p2x53y36.eq)
    (group_add (panels_sound (f:=53) bankProof2 42 9 _ 14 p2x53y42Base.eq p2x53y42.eq)
    (group_add (panels_sound (f:=53) bankProof2 51 22 _ 14 p2x53y51Base.eq p2x53y51.eq)
    (group_add (panels_sound (f:=53) bankProof2 73 35 _ 11 p2x53y73Base.eq p2x53y73.eq)
    (group_end (f:=53) (j:=108) (by decide) 2))))))))))))))

theorem rowProof2x54 : rowGroup 2 54 0 di2a54 :=
  (group_add (panels_sound (f:=54) bankProof2 0 7 _ 0 p2x54y0Base.eq p2x54y0.eq)
    (group_add (panels_sound (f:=54) bankProof2 7 1 _ 0 p2x54y7Base.eq p2x54y7.eq)
    (group_add (panels_sound (f:=54) bankProof2 8 1 _ 0 p2x54y8Base.eq p2x54y8.eq)
    (group_add (panels_sound (f:=54) bankProof2 9 1 _ 0 p2x54y9Base.eq p2x54y9.eq)
    (group_add (panels_sound (f:=54) bankProof2 10 1 _ 0 p2x54y10Base.eq p2x54y10.eq)
    (group_add (panels_sound (f:=54) bankProof2 11 1 _ 0 p2x54y11Base.eq p2x54y11.eq)
    (group_add (panels_sound (f:=54) bankProof2 12 4 _ 14 p2x54y12Base.eq p2x54y12.eq)
    (group_add (panels_sound (f:=54) bankProof2 16 4 _ 14 p2x54y16Base.eq p2x54y16.eq)
    (group_add (panels_sound (f:=54) bankProof2 20 4 _ 14 p2x54y20Base.eq p2x54y20.eq)
    (group_add (panels_sound (f:=54) bankProof2 24 4 _ 14 p2x54y24Base.eq p2x54y24.eq)
    (group_add (panels_sound (f:=54) bankProof2 28 4 _ 14 p2x54y28Base.eq p2x54y28.eq)
    (group_add (panels_sound (f:=54) bankProof2 32 10 _ 14 p2x54y32Base.eq p2x54y32.eq)
    (group_add (panels_sound (f:=54) bankProof2 42 68 _ 13 p2x54y42Base.eq p2x54y42.eq)
    (group_end (f:=54) (j:=110) (by decide) 2))))))))))))))

theorem rowProof2x55 : rowGroup 2 55 0 di2a55 :=
  (group_add (panels_sound (f:=55) bankProof2 0 7 _ 0 p2x55y0Base.eq p2x55y0.eq)
    (group_add (panels_sound (f:=55) bankProof2 7 1 _ 0 p2x55y7Base.eq p2x55y7.eq)
    (group_add (panels_sound (f:=55) bankProof2 8 1 _ 0 p2x55y8Base.eq p2x55y8.eq)
    (group_add (panels_sound (f:=55) bankProof2 9 1 _ 0 p2x55y9Base.eq p2x55y9.eq)
    (group_add (panels_sound (f:=55) bankProof2 10 1 _ 0 p2x55y10Base.eq p2x55y10.eq)
    (group_add (panels_sound (f:=55) bankProof2 11 1 _ 0 p2x55y11Base.eq p2x55y11.eq)
    (group_add (panels_sound (f:=55) bankProof2 12 1 _ 0 p2x55y12Base.eq p2x55y12.eq)
    (group_add (panels_sound (f:=55) bankProof2 13 1 _ 0 p2x55y13Base.eq p2x55y13.eq)
    (group_add (panels_sound (f:=55) bankProof2 14 4 _ 14 p2x55y14Base.eq p2x55y14.eq)
    (group_add (panels_sound (f:=55) bankProof2 18 94 _ 14 p2x55y18Base.eq p2x55y18.eq)
    (group_end (f:=55) (j:=112) (by decide) 2)))))))))))

theorem rowProof2x56 : rowGroup 2 56 0 di2a56 :=
  (group_add (panels_sound (f:=56) bankProof2 0 114 _ 0 p2x56y0Base.eq p2x56y0.eq)
    (group_end (f:=56) (j:=114) (by decide) 2))

theorem marketProof2Row45 : sweepBank 2 45 [di2a45,di2a46,di2a47,di2a48,di2a49,di2a50,di2a51,di2a52,di2a53,di2a54,di2a55,di2a56] :=
  (sweep_add rowProof2x45
    (sweep_add rowProof2x46
    (sweep_add rowProof2x47
    (sweep_add rowProof2x48
    (sweep_add rowProof2x49
    (sweep_add rowProof2x50
    (sweep_add rowProof2x51
    (sweep_add rowProof2x52
    (sweep_add rowProof2x53
    (sweep_add rowProof2x54
    (sweep_add rowProof2x55
    (sweep_add rowProof2x56
    (sweep_end (r:=2) (f:=57) (by decide))))))))))))))

theorem marketProof2Row30 : sweepBank 2 30 [di2a30,di2a31,di2a32,di2a33,di2a34,di2a35,di2a36,di2a37,di2a38,di2a39,di2a40,di2a41,di2a42,di2a43,di2a44,di2a45,di2a46,di2a47,di2a48,di2a49,di2a50,di2a51,di2a52,di2a53,di2a54,di2a55,di2a56] :=
  (sweep_add rowProof2x30
    (sweep_add rowProof2x31
    (sweep_add rowProof2x32
    (sweep_add rowProof2x33
    (sweep_add rowProof2x34
    (sweep_add rowProof2x35
    (sweep_add rowProof2x36
    (sweep_add rowProof2x37
    (sweep_add rowProof2x38
    (sweep_add rowProof2x39
    (sweep_add rowProof2x40
    (sweep_add rowProof2x41
    (sweep_add rowProof2x42
    (sweep_add rowProof2x43
    (sweep_add rowProof2x44
    marketProof2Row45)))))))))))))))

theorem marketProof2Row15 : sweepBank 2 15 [di2a15,di2a16,di2a17,di2a18,di2a19,di2a20,di2a21,di2a22,di2a23,di2a24,di2a25,di2a26,di2a27,di2a28,di2a29,di2a30,di2a31,di2a32,di2a33,di2a34,di2a35,di2a36,di2a37,di2a38,di2a39,di2a40,di2a41,di2a42,di2a43,di2a44,di2a45,di2a46,di2a47,di2a48,di2a49,di2a50,di2a51,di2a52,di2a53,di2a54,di2a55,di2a56] :=
  (sweep_add rowProof2x15
    (sweep_add rowProof2x16
    (sweep_add rowProof2x17
    (sweep_add rowProof2x18
    (sweep_add rowProof2x19
    (sweep_add rowProof2x20
    (sweep_add rowProof2x21
    (sweep_add rowProof2x22
    (sweep_add rowProof2x23
    (sweep_add rowProof2x24
    (sweep_add rowProof2x25
    (sweep_add rowProof2x26
    (sweep_add rowProof2x27
    (sweep_add rowProof2x28
    (sweep_add rowProof2x29
    marketProof2Row30)))))))))))))))

theorem marketProof2 : sweepBank 2 0 library2 :=
  (sweep_add rowProof2x0
    (sweep_add rowProof2x1
    (sweep_add rowProof2x2
    (sweep_add rowProof2x3
    (sweep_add rowProof2x4
    (sweep_add rowProof2x5
    (sweep_add rowProof2x6
    (sweep_add rowProof2x7
    (sweep_add rowProof2x8
    (sweep_add rowProof2x9
    (sweep_add rowProof2x10
    (sweep_add rowProof2x11
    (sweep_add rowProof2x12
    (sweep_add rowProof2x13
    (sweep_add rowProof2x14
    marketProof2Row15)))))))))))))))

end OrderTriple.Witness
