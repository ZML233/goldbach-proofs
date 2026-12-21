import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMJoin1

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMDone.
-/
namespace Neighbours.Sieve

lemma MidD6006P38 : Rows midTest 6006 1073741824 1 1 11 57 :=
  Rows.join MidD6006P33 MidD6006P37

lemma MidD6006P39 : Rows midTest 6006 1073741824 1 1 1 57 :=
  Rows.join MidD6006P29 MidD6006P38

lemma MidD6006 : Sweep midTest 6006 1073741824 1 1 :=
  swept MidD6006P39 (by decide +kernel)

lemma MidD10010P19 : Rows midTest 10010 1073741824 1 1 1 3 :=
  Rows.join MidD10010P1 MidD10010P2

lemma MidD10010P20 : Rows midTest 10010 1073741824 1 1 3 5 :=
  Rows.join MidD10010P3 MidD10010P4

lemma MidD10010P21 : Rows midTest 10010 1073741824 1 1 1 5 :=
  Rows.join MidD10010P19 MidD10010P20

lemma MidD10010P22 : Rows midTest 10010 1073741824 1 1 5 7 :=
  Rows.join MidD10010P5 MidD10010P6

lemma MidD10010P23 : Rows midTest 10010 1073741824 1 1 8 10 :=
  Rows.join MidD10010P8 MidD10010P9

lemma MidD10010P24 : Rows midTest 10010 1073741824 1 1 7 10 :=
  Rows.join MidD10010P7 MidD10010P23

lemma MidD10010P25 : Rows midTest 10010 1073741824 1 1 5 10 :=
  Rows.join MidD10010P22 MidD10010P24

lemma MidD10010P26 : Rows midTest 10010 1073741824 1 1 1 10 :=
  Rows.join MidD10010P21 MidD10010P25

lemma MidD10010P27 : Rows midTest 10010 1073741824 1 1 10 12 :=
  Rows.join MidD10010P10 MidD10010P11

lemma MidD10010P28 : Rows midTest 10010 1073741824 1 1 12 15 :=
  Rows.join MidD10010P12 MidD10010P13

lemma MidD10010P29 : Rows midTest 10010 1073741824 1 1 10 15 :=
  Rows.join MidD10010P27 MidD10010P28

lemma MidD10010P30 : Rows midTest 10010 1073741824 1 1 15 19 :=
  Rows.join MidD10010P14 MidD10010P15

lemma MidD10010P31 : Rows midTest 10010 1073741824 1 1 23 48 :=
  Rows.join MidD10010P17 MidD10010P18

lemma MidD10010P32 : Rows midTest 10010 1073741824 1 1 19 48 :=
  Rows.join MidD10010P16 MidD10010P31

lemma MidD10010P33 : Rows midTest 10010 1073741824 1 1 15 48 :=
  Rows.join MidD10010P30 MidD10010P32

lemma MidD10010P34 : Rows midTest 10010 1073741824 1 1 10 48 :=
  Rows.join MidD10010P29 MidD10010P33

lemma MidD10010P35 : Rows midTest 10010 1073741824 1 1 1 48 :=
  Rows.join MidD10010P26 MidD10010P34

lemma MidD10010 : Sweep midTest 10010 1073741824 1 1 :=
  swept MidD10010P35 (by decide +kernel)

lemma MidD15015P18 : Rows midTest 15015 1073741824 1 1 1 3 :=
  Rows.join MidD15015P1 MidD15015P2

lemma MidD15015P19 : Rows midTest 15015 1073741824 1 1 3 5 :=
  Rows.join MidD15015P3 MidD15015P4

lemma MidD15015P20 : Rows midTest 15015 1073741824 1 1 1 5 :=
  Rows.join MidD15015P18 MidD15015P19

lemma MidD15015P21 : Rows midTest 15015 1073741824 1 1 5 7 :=
  Rows.join MidD15015P5 MidD15015P6

lemma MidD15015P22 : Rows midTest 15015 1073741824 1 1 7 9 :=
  Rows.join MidD15015P7 MidD15015P8

lemma MidD15015P23 : Rows midTest 15015 1073741824 1 1 5 9 :=
  Rows.join MidD15015P21 MidD15015P22

lemma MidD15015P24 : Rows midTest 15015 1073741824 1 1 1 9 :=
  Rows.join MidD15015P20 MidD15015P23

lemma MidD15015P25 : Rows midTest 15015 1073741824 1 1 9 11 :=
  Rows.join MidD15015P9 MidD15015P10

lemma MidD15015P26 : Rows midTest 15015 1073741824 1 1 11 13 :=
  Rows.join MidD15015P11 MidD15015P12

lemma MidD15015P27 : Rows midTest 15015 1073741824 1 1 9 13 :=
  Rows.join MidD15015P25 MidD15015P26

lemma MidD15015P28 : Rows midTest 15015 1073741824 1 1 13 17 :=
  Rows.join MidD15015P13 MidD15015P14

lemma MidD15015P29 : Rows midTest 15015 1073741824 1 1 20 42 :=
  Rows.join MidD15015P16 MidD15015P17

lemma MidD15015P30 : Rows midTest 15015 1073741824 1 1 17 42 :=
  Rows.join MidD15015P15 MidD15015P29

lemma MidD15015P31 : Rows midTest 15015 1073741824 1 1 13 42 :=
  Rows.join MidD15015P28 MidD15015P30

lemma MidD15015P32 : Rows midTest 15015 1073741824 1 1 9 42 :=
  Rows.join MidD15015P27 MidD15015P31

lemma MidD15015P33 : Rows midTest 15015 1073741824 1 1 1 42 :=
  Rows.join MidD15015P24 MidD15015P32

lemma MidD15015 : Sweep midTest 15015 1073741824 1 1 :=
  swept MidD15015P33 (by decide +kernel)

lemma MidD30030P15 : Rows midTest 30030 1073741824 1 1 2 4 :=
  Rows.join MidD30030P2 MidD30030P3

lemma MidD30030P16 : Rows midTest 30030 1073741824 1 1 1 4 :=
  Rows.join MidD30030P1 MidD30030P15

lemma MidD30030P17 : Rows midTest 30030 1073741824 1 1 4 6 :=
  Rows.join MidD30030P4 MidD30030P5

lemma MidD30030P18 : Rows midTest 30030 1073741824 1 1 6 8 :=
  Rows.join MidD30030P6 MidD30030P7

lemma MidD30030P19 : Rows midTest 30030 1073741824 1 1 4 8 :=
  Rows.join MidD30030P17 MidD30030P18

lemma MidD30030P20 : Rows midTest 30030 1073741824 1 1 1 8 :=
  Rows.join MidD30030P16 MidD30030P19

lemma MidD30030P21 : Rows midTest 30030 1073741824 1 1 9 12 :=
  Rows.join MidD30030P9 MidD30030P10

lemma MidD30030P22 : Rows midTest 30030 1073741824 1 1 8 12 :=
  Rows.join MidD30030P8 MidD30030P21

lemma MidD30030P23 : Rows midTest 30030 1073741824 1 1 12 16 :=
  Rows.join MidD30030P11 MidD30030P12

lemma MidD30030P24 : Rows midTest 30030 1073741824 1 1 16 33 :=
  Rows.join MidD30030P13 MidD30030P14

lemma MidD30030P25 : Rows midTest 30030 1073741824 1 1 12 33 :=
  Rows.join MidD30030P23 MidD30030P24

lemma MidD30030P26 : Rows midTest 30030 1073741824 1 1 8 33 :=
  Rows.join MidD30030P22 MidD30030P25

lemma MidD30030P27 : Rows midTest 30030 1073741824 1 1 1 33 :=
  Rows.join MidD30030P20 MidD30030P26

lemma MidD30030 : Sweep midTest 30030 1073741824 1 1 :=
  swept MidD30030P27 (by decide +kernel)

end Neighbours.Sieve
