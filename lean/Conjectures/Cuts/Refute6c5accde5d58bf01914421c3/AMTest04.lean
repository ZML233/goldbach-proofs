import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMTest04.
-/
namespace Neighbours.Sieve

lemma MidD1430P17 : Rows midTest 1430 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P18 : Rows midTest 1430 1073741824 1 1 19 20 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P19 : Rows midTest 1430 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P20 : Rows midTest 1430 1073741824 1 1 22 23 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P21 : Rows midTest 1430 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P22 : Rows midTest 1430 1073741824 1 1 25 28 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P23 : Rows midTest 1430 1073741824 1 1 28 32 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD1430P24 : Rows midTest 1430 1073741824 1 1 32 37 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD1430P25 : Rows midTest 1430 1073741824 1 1 37 44 :=
  plain_ok (nt:=7) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD1430P26 : Rows midTest 1430 1073741824 1 1 44 58 :=
  plain_ok (nt:=14) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD1430P27 : Rows midTest 1430 1073741824 1 1 58 91 :=
  plain_ok (nt:=33) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD2002P1 : Span midTest 2002 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD2002P3 : Rows midTest 2002 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=258) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P4 : Rows midTest 2002 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=140) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P5 : Rows midTest 2002 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=91) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P6 : Rows midTest 2002 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=65) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P7 : Rows midTest 2002 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P8 : Rows midTest 2002 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P9 : Rows midTest 2002 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P10 : Rows midTest 2002 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P11 : Rows midTest 2002 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P12 : Rows midTest 2002 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P13 : Rows midTest 2002 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P14 : Rows midTest 2002 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P15 : Rows midTest 2002 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P16 : Rows midTest 2002 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P17 : Rows midTest 2002 1073741824 1 1 18 19 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P18 : Rows midTest 2002 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P19 : Rows midTest 2002 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P20 : Rows midTest 2002 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2002P21 : Rows midTest 2002 1073741824 1 1 25 28 :=
  plain_ok (nt:=3) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD2002P22 : Rows midTest 2002 1073741824 1 1 28 33 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD2002P23 : Rows midTest 2002 1073741824 1 1 33 40 :=
  plain_ok (nt:=7) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD2002P24 : Rows midTest 2002 1073741824 1 1 40 52 :=
  plain_ok (nt:=12) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD2002P25 : Rows midTest 2002 1073741824 1 1 52 82 :=
  plain_ok (nt:=30) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD2145P1 : Span midTest 2145 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD2145P3 : Rows midTest 2145 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=250) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P4 : Rows midTest 2145 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=136) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P5 : Rows midTest 2145 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=88) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P6 : Rows midTest 2145 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P7 : Rows midTest 2145 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P8 : Rows midTest 2145 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P9 : Rows midTest 2145 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P10 : Rows midTest 2145 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P11 : Rows midTest 2145 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P12 : Rows midTest 2145 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P13 : Rows midTest 2145 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P14 : Rows midTest 2145 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P15 : Rows midTest 2145 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P16 : Rows midTest 2145 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P17 : Rows midTest 2145 1073741824 1 1 18 19 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P18 : Rows midTest 2145 1073741824 1 1 19 20 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P19 : Rows midTest 2145 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P20 : Rows midTest 2145 1073741824 1 1 22 25 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2145P21 : Rows midTest 2145 1073741824 1 1 25 28 :=
  plain_ok (nt:=3) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD2145P22 : Rows midTest 2145 1073741824 1 1 28 32 :=
  plain_ok (nt:=4) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD2145P23 : Rows midTest 2145 1073741824 1 1 32 39 :=
  plain_ok (nt:=7) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD2145P24 : Rows midTest 2145 1073741824 1 1 39 51 :=
  plain_ok (nt:=12) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD2145P25 : Rows midTest 2145 1073741824 1 1 51 80 :=
  plain_ok (nt:=29) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD2310P1 : Span midTest 2310 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD2310P3 : Rows midTest 2310 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=241) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P4 : Rows midTest 2310 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=131) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P5 : Rows midTest 2310 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P6 : Rows midTest 2310 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P7 : Rows midTest 2310 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P8 : Rows midTest 2310 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P9 : Rows midTest 2310 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P10 : Rows midTest 2310 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P11 : Rows midTest 2310 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P12 : Rows midTest 2310 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P13 : Rows midTest 2310 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P14 : Rows midTest 2310 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P15 : Rows midTest 2310 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P16 : Rows midTest 2310 1073741824 1 1 17 18 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P17 : Rows midTest 2310 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P18 : Rows midTest 2310 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P19 : Rows midTest 2310 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2310P20 : Rows midTest 2310 1073741824 1 1 24 27 :=
  plain_ok (nt:=3) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD2310P21 : Rows midTest 2310 1073741824 1 1 27 31 :=
  plain_ok (nt:=4) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD2310P22 : Rows midTest 2310 1073741824 1 1 31 38 :=
  plain_ok (nt:=7) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD2310P23 : Rows midTest 2310 1073741824 1 1 38 49 :=
  plain_ok (nt:=11) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD2310P24 : Rows midTest 2310 1073741824 1 1 49 78 :=
  plain_ok (nt:=29) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD2730P1 : Span midTest 2730 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD2730P3 : Rows midTest 2730 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=221) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P4 : Rows midTest 2730 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P5 : Rows midTest 2730 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=78) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P6 : Rows midTest 2730 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P7 : Rows midTest 2730 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P8 : Rows midTest 2730 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P9 : Rows midTest 2730 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P10 : Rows midTest 2730 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P11 : Rows midTest 2730 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P12 : Rows midTest 2730 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P13 : Rows midTest 2730 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P14 : Rows midTest 2730 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P15 : Rows midTest 2730 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P16 : Rows midTest 2730 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P17 : Rows midTest 2730 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P18 : Rows midTest 2730 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P19 : Rows midTest 2730 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2730P20 : Rows midTest 2730 1073741824 1 1 23 26 :=
  plain_ok (nt:=3) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD2730P21 : Rows midTest 2730 1073741824 1 1 26 30 :=
  plain_ok (nt:=4) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD2730P22 : Rows midTest 2730 1073741824 1 1 30 36 :=
  plain_ok (nt:=6) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD2730P23 : Rows midTest 2730 1073741824 1 1 36 47 :=
  plain_ok (nt:=11) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD2730P24 : Rows midTest 2730 1073741824 1 1 47 74 :=
  plain_ok (nt:=27) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD3003P1 : Span midTest 3003 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD3003P3 : Rows midTest 3003 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=211) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P4 : Rows midTest 3003 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=115) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P5 : Rows midTest 3003 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P6 : Rows midTest 3003 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P7 : Rows midTest 3003 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P8 : Rows midTest 3003 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P9 : Rows midTest 3003 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P10 : Rows midTest 3003 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P11 : Rows midTest 3003 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P12 : Rows midTest 3003 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P13 : Rows midTest 3003 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P14 : Rows midTest 3003 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P15 : Rows midTest 3003 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P16 : Rows midTest 3003 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P17 : Rows midTest 3003 1073741824 1 1 17 18 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P18 : Rows midTest 3003 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P19 : Rows midTest 3003 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3003P20 : Rows midTest 3003 1073741824 1 1 22 25 :=
  plain_ok (nt:=3) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD3003P21 : Rows midTest 3003 1073741824 1 1 25 29 :=
  plain_ok (nt:=4) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD3003P22 : Rows midTest 3003 1073741824 1 1 29 35 :=
  plain_ok (nt:=6) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD3003P23 : Rows midTest 3003 1073741824 1 1 35 45 :=
  plain_ok (nt:=10) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD3003P24 : Rows midTest 3003 1073741824 1 1 45 71 :=
  plain_ok (nt:=26) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD4290P1 : Rows midTest 4290 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=500) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P2 : Rows midTest 4290 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=176) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P3 : Rows midTest 4290 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=96) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P4 : Rows midTest 4290 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=62) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P5 : Rows midTest 4290 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P6 : Rows midTest 4290 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P7 : Rows midTest 4290 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P8 : Rows midTest 4290 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P9 : Rows midTest 4290 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P10 : Rows midTest 4290 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P11 : Rows midTest 4290 1073741824 1 1 11 13 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P12 : Rows midTest 4290 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P13 : Rows midTest 4290 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P14 : Rows midTest 4290 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P15 : Rows midTest 4290 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P16 : Rows midTest 4290 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD4290P17 : Rows midTest 4290 1073741824 1 1 20 22 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD4290P18 : Rows midTest 4290 1073741824 1 1 22 26 :=
  plain_ok (nt:=4) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD4290P19 : Rows midTest 4290 1073741824 1 1 26 31 :=
  plain_ok (nt:=5) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD4290P20 : Rows midTest 4290 1073741824 1 1 31 40 :=
  plain_ok (nt:=9) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD4290P21 : Rows midTest 4290 1073741824 1 1 40 64 :=
  plain_ok (nt:=24) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD5005P1 : Rows midTest 5005 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=463) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P2 : Rows midTest 5005 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=163) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P3 : Rows midTest 5005 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P4 : Rows midTest 5005 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P5 : Rows midTest 5005 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P6 : Rows midTest 5005 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P7 : Rows midTest 5005 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P8 : Rows midTest 5005 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P9 : Rows midTest 5005 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P10 : Rows midTest 5005 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P11 : Rows midTest 5005 1073741824 1 1 11 13 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P12 : Rows midTest 5005 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P13 : Rows midTest 5005 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P14 : Rows midTest 5005 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P15 : Rows midTest 5005 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5005P16 : Rows midTest 5005 1073741824 1 1 19 21 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD5005P17 : Rows midTest 5005 1073741824 1 1 21 24 :=
  plain_ok (nt:=3) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD5005P18 : Rows midTest 5005 1073741824 1 1 24 29 :=
  plain_ok (nt:=5) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD5005P19 : Rows midTest 5005 1073741824 1 1 29 38 :=
  plain_ok (nt:=9) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD5005P20 : Rows midTest 5005 1073741824 1 1 38 60 :=
  plain_ok (nt:=22) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD6006P1 : Rows midTest 6006 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=422) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P2 : Rows midTest 6006 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=149) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P3 : Rows midTest 6006 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=81) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P4 : Rows midTest 6006 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P5 : Rows midTest 6006 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P6 : Rows midTest 6006 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P7 : Rows midTest 6006 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P8 : Rows midTest 6006 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P9 : Rows midTest 6006 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P10 : Rows midTest 6006 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P11 : Rows midTest 6006 1073741824 1 1 11 13 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P12 : Rows midTest 6006 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P13 : Rows midTest 6006 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P14 : Rows midTest 6006 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P15 : Rows midTest 6006 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6006P16 : Rows midTest 6006 1073741824 1 1 18 20 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD6006P17 : Rows midTest 6006 1073741824 1 1 20 23 :=
  plain_ok (nt:=3) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD6006P18 : Rows midTest 6006 1073741824 1 1 23 28 :=
  plain_ok (nt:=5) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD6006P19 : Rows midTest 6006 1073741824 1 1 28 36 :=
  plain_ok (nt:=8) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD6006P20 : Rows midTest 6006 1073741824 1 1 36 57 :=
  plain_ok (nt:=21) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD10010P1 : Rows midTest 10010 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=327) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P2 : Rows midTest 10010 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=115) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P3 : Rows midTest 10010 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P4 : Rows midTest 10010 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P5 : Rows midTest 10010 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P6 : Rows midTest 10010 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P7 : Rows midTest 10010 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P8 : Rows midTest 10010 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P9 : Rows midTest 10010 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P10 : Rows midTest 10010 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P11 : Rows midTest 10010 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P12 : Rows midTest 10010 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P13 : Rows midTest 10010 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10010P14 : Rows midTest 10010 1073741824 1 1 15 17 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD10010P15 : Rows midTest 10010 1073741824 1 1 17 19 :=
  plain_ok (nt:=2) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD10010P16 : Rows midTest 10010 1073741824 1 1 19 23 :=
  plain_ok (nt:=4) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD10010P17 : Rows midTest 10010 1073741824 1 1 23 30 :=
  plain_ok (nt:=7) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD10010P18 : Rows midTest 10010 1073741824 1 1 30 48 :=
  plain_ok (nt:=18) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD15015P1 : Rows midTest 15015 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=267) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P2 : Rows midTest 15015 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P3 : Rows midTest 15015 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P4 : Rows midTest 15015 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P5 : Rows midTest 15015 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P6 : Rows midTest 15015 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P7 : Rows midTest 15015 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P8 : Rows midTest 15015 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P9 : Rows midTest 15015 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P10 : Rows midTest 15015 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P11 : Rows midTest 15015 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P12 : Rows midTest 15015 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15015P13 : Rows midTest 15015 1073741824 1 1 13 15 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD15015P14 : Rows midTest 15015 1073741824 1 1 15 17 :=
  plain_ok (nt:=2) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD15015P15 : Rows midTest 15015 1073741824 1 1 17 20 :=
  plain_ok (nt:=3) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD15015P16 : Rows midTest 15015 1073741824 1 1 20 27 :=
  plain_ok (nt:=7) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD15015P17 : Rows midTest 15015 1073741824 1 1 27 42 :=
  plain_ok (nt:=15) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD30030P1 : Rows midTest 30030 1073741824 1 1 1 2 :=
  filtered_ok (nt:=1) (n:=189) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P2 : Rows midTest 30030 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P3 : Rows midTest 30030 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P4 : Rows midTest 30030 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P5 : Rows midTest 30030 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P6 : Rows midTest 30030 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P7 : Rows midTest 30030 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P8 : Rows midTest 30030 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P9 : Rows midTest 30030 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30030P10 : Rows midTest 30030 1073741824 1 1 10 12 :=
  plain_ok (nt:=2) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD30030P11 : Rows midTest 30030 1073741824 1 1 12 14 :=
  plain_ok (nt:=2) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD30030P12 : Rows midTest 30030 1073741824 1 1 14 16 :=
  plain_ok (nt:=2) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD30030P13 : Rows midTest 30030 1073741824 1 1 16 21 :=
  plain_ok (nt:=5) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD30030P14 : Rows midTest 30030 1073741824 1 1 21 33 :=
  plain_ok (nt:=12) (n:=1) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
