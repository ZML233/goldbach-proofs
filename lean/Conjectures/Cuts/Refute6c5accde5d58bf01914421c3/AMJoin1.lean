import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMJoin0

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMJoin1.
-/
namespace Neighbours.Sieve

lemma MidD77P71 : Rows midTest 77 1073741824 1 1 116 241 :=
  Rows.join MidD77P39 MidD77P40

lemma MidD77P72 : Rows midTest 77 1073741824 1 1 96 241 :=
  Rows.join MidD77P38 MidD77P71

lemma MidD77P73 : Rows midTest 77 1073741824 1 1 73 241 :=
  Rows.join MidD77P70 MidD77P72

lemma MidD77P74 : Rows midTest 77 1073741824 1 1 46 241 :=
  Rows.join MidD77P69 MidD77P73

lemma MidD77P75 : Rows midTest 77 1073741824 1 1 22 241 :=
  Rows.join MidD77P65 MidD77P74

lemma MidD77P76 : Rows midTest 77 1073741824 1 1 1 241 :=
  Rows.join MidD77P57 MidD77P75

lemma MidD77 : Sweep midTest 77 1073741824 1 1 :=
  swept MidD77P76 (by decide +kernel)

lemma MidD78P2 : Rows midTest 78 1073741824 1 1 1 2 :=
  row_ok (n:=3712) MidD78P1 (by decide +kernel)

lemma MidD78P4 : Rows midTest 78 1073741824 1 1 2 3 :=
  row_ok (n:=1344) MidD78P3 (by decide +kernel)

lemma MidD78P6 : Rows midTest 78 1073741824 1 1 3 4 :=
  row_ok (n:=768) MidD78P5 (by decide +kernel)

lemma MidD78P41 : Rows midTest 78 1073741824 1 1 1 3 :=
  Rows.join MidD78P2 MidD78P4

lemma MidD78P42 : Rows midTest 78 1073741824 1 1 3 5 :=
  Rows.join MidD78P6 MidD78P7

lemma MidD78P43 : Rows midTest 78 1073741824 1 1 1 5 :=
  Rows.join MidD78P41 MidD78P42

lemma MidD78P44 : Rows midTest 78 1073741824 1 1 5 7 :=
  Rows.join MidD78P8 MidD78P9

lemma MidD78P45 : Rows midTest 78 1073741824 1 1 8 10 :=
  Rows.join MidD78P11 MidD78P12

lemma MidD78P46 : Rows midTest 78 1073741824 1 1 7 10 :=
  Rows.join MidD78P10 MidD78P45

lemma MidD78P47 : Rows midTest 78 1073741824 1 1 5 10 :=
  Rows.join MidD78P44 MidD78P46

lemma MidD78P48 : Rows midTest 78 1073741824 1 1 1 10 :=
  Rows.join MidD78P43 MidD78P47

lemma MidD78P49 : Rows midTest 78 1073741824 1 1 10 12 :=
  Rows.join MidD78P13 MidD78P14

lemma MidD78P50 : Rows midTest 78 1073741824 1 1 12 14 :=
  Rows.join MidD78P15 MidD78P16

lemma MidD78P51 : Rows midTest 78 1073741824 1 1 10 14 :=
  Rows.join MidD78P49 MidD78P50

lemma MidD78P52 : Rows midTest 78 1073741824 1 1 14 16 :=
  Rows.join MidD78P17 MidD78P18

lemma MidD78P53 : Rows midTest 78 1073741824 1 1 18 22 :=
  Rows.join MidD78P20 MidD78P21

lemma MidD78P54 : Rows midTest 78 1073741824 1 1 16 22 :=
  Rows.join MidD78P19 MidD78P53

lemma MidD78P55 : Rows midTest 78 1073741824 1 1 14 22 :=
  Rows.join MidD78P52 MidD78P54

lemma MidD78P56 : Rows midTest 78 1073741824 1 1 10 22 :=
  Rows.join MidD78P51 MidD78P55

lemma MidD78P57 : Rows midTest 78 1073741824 1 1 1 22 :=
  Rows.join MidD78P48 MidD78P56

lemma MidD78P58 : Rows midTest 78 1073741824 1 1 22 26 :=
  Rows.join MidD78P22 MidD78P23

lemma MidD78P59 : Rows midTest 78 1073741824 1 1 26 32 :=
  Rows.join MidD78P24 MidD78P25

lemma MidD78P60 : Rows midTest 78 1073741824 1 1 22 32 :=
  Rows.join MidD78P58 MidD78P59

lemma MidD78P61 : Rows midTest 78 1073741824 1 1 32 37 :=
  Rows.join MidD78P26 MidD78P27

lemma MidD78P62 : Rows midTest 78 1073741824 1 1 40 49 :=
  Rows.join MidD78P29 MidD78P30

lemma MidD78P63 : Rows midTest 78 1073741824 1 1 37 49 :=
  Rows.join MidD78P28 MidD78P62

lemma MidD78P64 : Rows midTest 78 1073741824 1 1 32 49 :=
  Rows.join MidD78P61 MidD78P63

lemma MidD78P65 : Rows midTest 78 1073741824 1 1 22 49 :=
  Rows.join MidD78P60 MidD78P64

lemma MidD78P66 : Rows midTest 78 1073741824 1 1 49 56 :=
  Rows.join MidD78P31 MidD78P32

lemma MidD78P67 : Rows midTest 78 1073741824 1 1 60 73 :=
  Rows.join MidD78P34 MidD78P35

lemma MidD78P68 : Rows midTest 78 1073741824 1 1 56 73 :=
  Rows.join MidD78P33 MidD78P67

lemma MidD78P69 : Rows midTest 78 1073741824 1 1 49 73 :=
  Rows.join MidD78P66 MidD78P68

lemma MidD78P70 : Rows midTest 78 1073741824 1 1 73 96 :=
  Rows.join MidD78P36 MidD78P37

lemma MidD78P71 : Rows midTest 78 1073741824 1 1 116 240 :=
  Rows.join MidD78P39 MidD78P40

lemma MidD78P72 : Rows midTest 78 1073741824 1 1 96 240 :=
  Rows.join MidD78P38 MidD78P71

lemma MidD78P73 : Rows midTest 78 1073741824 1 1 73 240 :=
  Rows.join MidD78P70 MidD78P72

lemma MidD78P74 : Rows midTest 78 1073741824 1 1 49 240 :=
  Rows.join MidD78P69 MidD78P73

lemma MidD78P75 : Rows midTest 78 1073741824 1 1 22 240 :=
  Rows.join MidD78P65 MidD78P74

lemma MidD78P76 : Rows midTest 78 1073741824 1 1 1 240 :=
  Rows.join MidD78P57 MidD78P75

lemma MidD78 : Sweep midTest 78 1073741824 1 1 :=
  swept MidD78P76 (by decide +kernel)

lemma MidD91P2 : Rows midTest 91 1073741824 1 1 1 2 :=
  row_ok (n:=3456) MidD91P1 (by decide +kernel)

lemma MidD91P4 : Rows midTest 91 1073741824 1 1 2 3 :=
  row_ok (n:=1216) MidD91P3 (by decide +kernel)

lemma MidD91P6 : Rows midTest 91 1073741824 1 1 3 4 :=
  row_ok (n:=704) MidD91P5 (by decide +kernel)

lemma MidD91P40 : Rows midTest 91 1073741824 1 1 1 3 :=
  Rows.join MidD91P2 MidD91P4

lemma MidD91P41 : Rows midTest 91 1073741824 1 1 3 5 :=
  Rows.join MidD91P6 MidD91P7

lemma MidD91P42 : Rows midTest 91 1073741824 1 1 1 5 :=
  Rows.join MidD91P40 MidD91P41

lemma MidD91P43 : Rows midTest 91 1073741824 1 1 5 7 :=
  Rows.join MidD91P8 MidD91P9

lemma MidD91P44 : Rows midTest 91 1073741824 1 1 8 10 :=
  Rows.join MidD91P11 MidD91P12

lemma MidD91P45 : Rows midTest 91 1073741824 1 1 7 10 :=
  Rows.join MidD91P10 MidD91P44

lemma MidD91P46 : Rows midTest 91 1073741824 1 1 5 10 :=
  Rows.join MidD91P43 MidD91P45

lemma MidD91P47 : Rows midTest 91 1073741824 1 1 1 10 :=
  Rows.join MidD91P42 MidD91P46

lemma MidD91P48 : Rows midTest 91 1073741824 1 1 10 12 :=
  Rows.join MidD91P13 MidD91P14

lemma MidD91P49 : Rows midTest 91 1073741824 1 1 12 14 :=
  Rows.join MidD91P15 MidD91P16

lemma MidD91P50 : Rows midTest 91 1073741824 1 1 10 14 :=
  Rows.join MidD91P48 MidD91P49

lemma MidD91P51 : Rows midTest 91 1073741824 1 1 14 16 :=
  Rows.join MidD91P17 MidD91P18

lemma MidD91P52 : Rows midTest 91 1073741824 1 1 18 22 :=
  Rows.join MidD91P20 MidD91P21

lemma MidD91P53 : Rows midTest 91 1073741824 1 1 16 22 :=
  Rows.join MidD91P19 MidD91P52

lemma MidD91P54 : Rows midTest 91 1073741824 1 1 14 22 :=
  Rows.join MidD91P51 MidD91P53

lemma MidD91P55 : Rows midTest 91 1073741824 1 1 10 22 :=
  Rows.join MidD91P50 MidD91P54

lemma MidD91P56 : Rows midTest 91 1073741824 1 1 1 22 :=
  Rows.join MidD91P47 MidD91P55

lemma MidD91P57 : Rows midTest 91 1073741824 1 1 22 26 :=
  Rows.join MidD91P22 MidD91P23

lemma MidD91P58 : Rows midTest 91 1073741824 1 1 26 31 :=
  Rows.join MidD91P24 MidD91P25

lemma MidD91P59 : Rows midTest 91 1073741824 1 1 22 31 :=
  Rows.join MidD91P57 MidD91P58

lemma MidD91P60 : Rows midTest 91 1073741824 1 1 31 36 :=
  Rows.join MidD91P26 MidD91P27

lemma MidD91P61 : Rows midTest 91 1073741824 1 1 40 50 :=
  Rows.join MidD91P29 MidD91P30

lemma MidD91P62 : Rows midTest 91 1073741824 1 1 36 50 :=
  Rows.join MidD91P28 MidD91P61

lemma MidD91P63 : Rows midTest 91 1073741824 1 1 31 50 :=
  Rows.join MidD91P60 MidD91P62

lemma MidD91P64 : Rows midTest 91 1073741824 1 1 22 50 :=
  Rows.join MidD91P59 MidD91P63

lemma MidD91P65 : Rows midTest 91 1073741824 1 1 50 57 :=
  Rows.join MidD91P31 MidD91P32

lemma MidD91P66 : Rows midTest 91 1073741824 1 1 57 69 :=
  Rows.join MidD91P33 MidD91P34

lemma MidD91P67 : Rows midTest 91 1073741824 1 1 50 69 :=
  Rows.join MidD91P65 MidD91P66

lemma MidD91P68 : Rows midTest 91 1073741824 1 1 69 91 :=
  Rows.join MidD91P35 MidD91P36

lemma MidD91P69 : Rows midTest 91 1073741824 1 1 110 228 :=
  Rows.join MidD91P38 MidD91P39

lemma MidD91P70 : Rows midTest 91 1073741824 1 1 91 228 :=
  Rows.join MidD91P37 MidD91P69

lemma MidD91P71 : Rows midTest 91 1073741824 1 1 69 228 :=
  Rows.join MidD91P68 MidD91P70

lemma MidD91P72 : Rows midTest 91 1073741824 1 1 50 228 :=
  Rows.join MidD91P67 MidD91P71

lemma MidD91P73 : Rows midTest 91 1073741824 1 1 22 228 :=
  Rows.join MidD91P64 MidD91P72

lemma MidD91P74 : Rows midTest 91 1073741824 1 1 1 228 :=
  Rows.join MidD91P56 MidD91P73

lemma MidD91 : Sweep midTest 91 1073741824 1 1 :=
  swept MidD91P74 (by decide +kernel)

lemma MidD105P2 : Rows midTest 105 1073741824 1 1 1 2 :=
  row_ok (n:=3200) MidD105P1 (by decide +kernel)

lemma MidD105P4 : Rows midTest 105 1073741824 1 1 2 3 :=
  row_ok (n:=1152) MidD105P3 (by decide +kernel)

lemma MidD105P6 : Rows midTest 105 1073741824 1 1 3 4 :=
  row_ok (n:=640) MidD105P5 (by decide +kernel)

lemma MidD105P40 : Rows midTest 105 1073741824 1 1 1 3 :=
  Rows.join MidD105P2 MidD105P4

lemma MidD105P41 : Rows midTest 105 1073741824 1 1 3 5 :=
  Rows.join MidD105P6 MidD105P7

lemma MidD105P42 : Rows midTest 105 1073741824 1 1 1 5 :=
  Rows.join MidD105P40 MidD105P41

lemma MidD105P43 : Rows midTest 105 1073741824 1 1 5 7 :=
  Rows.join MidD105P8 MidD105P9

lemma MidD105P44 : Rows midTest 105 1073741824 1 1 8 10 :=
  Rows.join MidD105P11 MidD105P12

lemma MidD105P45 : Rows midTest 105 1073741824 1 1 7 10 :=
  Rows.join MidD105P10 MidD105P44

lemma MidD105P46 : Rows midTest 105 1073741824 1 1 5 10 :=
  Rows.join MidD105P43 MidD105P45

lemma MidD105P47 : Rows midTest 105 1073741824 1 1 1 10 :=
  Rows.join MidD105P42 MidD105P46

lemma MidD105P48 : Rows midTest 105 1073741824 1 1 10 12 :=
  Rows.join MidD105P13 MidD105P14

lemma MidD105P49 : Rows midTest 105 1073741824 1 1 12 14 :=
  Rows.join MidD105P15 MidD105P16

lemma MidD105P50 : Rows midTest 105 1073741824 1 1 10 14 :=
  Rows.join MidD105P48 MidD105P49

lemma MidD105P51 : Rows midTest 105 1073741824 1 1 14 16 :=
  Rows.join MidD105P17 MidD105P18

lemma MidD105P52 : Rows midTest 105 1073741824 1 1 18 22 :=
  Rows.join MidD105P20 MidD105P21

lemma MidD105P53 : Rows midTest 105 1073741824 1 1 16 22 :=
  Rows.join MidD105P19 MidD105P52

lemma MidD105P54 : Rows midTest 105 1073741824 1 1 14 22 :=
  Rows.join MidD105P51 MidD105P53

lemma MidD105P55 : Rows midTest 105 1073741824 1 1 10 22 :=
  Rows.join MidD105P50 MidD105P54

lemma MidD105P56 : Rows midTest 105 1073741824 1 1 1 22 :=
  Rows.join MidD105P47 MidD105P55

lemma MidD105P57 : Rows midTest 105 1073741824 1 1 22 26 :=
  Rows.join MidD105P22 MidD105P23

lemma MidD105P58 : Rows midTest 105 1073741824 1 1 26 30 :=
  Rows.join MidD105P24 MidD105P25

lemma MidD105P59 : Rows midTest 105 1073741824 1 1 22 30 :=
  Rows.join MidD105P57 MidD105P58

lemma MidD105P60 : Rows midTest 105 1073741824 1 1 30 35 :=
  Rows.join MidD105P26 MidD105P27

lemma MidD105P61 : Rows midTest 105 1073741824 1 1 38 47 :=
  Rows.join MidD105P29 MidD105P30

lemma MidD105P62 : Rows midTest 105 1073741824 1 1 35 47 :=
  Rows.join MidD105P28 MidD105P61

lemma MidD105P63 : Rows midTest 105 1073741824 1 1 30 47 :=
  Rows.join MidD105P60 MidD105P62

lemma MidD105P64 : Rows midTest 105 1073741824 1 1 22 47 :=
  Rows.join MidD105P59 MidD105P63

lemma MidD105P65 : Rows midTest 105 1073741824 1 1 47 55 :=
  Rows.join MidD105P31 MidD105P32

lemma MidD105P66 : Rows midTest 105 1073741824 1 1 55 66 :=
  Rows.join MidD105P33 MidD105P34

lemma MidD105P67 : Rows midTest 105 1073741824 1 1 47 66 :=
  Rows.join MidD105P65 MidD105P66

lemma MidD105P68 : Rows midTest 105 1073741824 1 1 66 87 :=
  Rows.join MidD105P35 MidD105P36

lemma MidD105P69 : Rows midTest 105 1073741824 1 1 105 218 :=
  Rows.join MidD105P38 MidD105P39

lemma MidD105P70 : Rows midTest 105 1073741824 1 1 87 218 :=
  Rows.join MidD105P37 MidD105P69

lemma MidD105P71 : Rows midTest 105 1073741824 1 1 66 218 :=
  Rows.join MidD105P68 MidD105P70

lemma MidD105P72 : Rows midTest 105 1073741824 1 1 47 218 :=
  Rows.join MidD105P67 MidD105P71

lemma MidD105P73 : Rows midTest 105 1073741824 1 1 22 218 :=
  Rows.join MidD105P64 MidD105P72

lemma MidD105P74 : Rows midTest 105 1073741824 1 1 1 218 :=
  Rows.join MidD105P56 MidD105P73

lemma MidD105 : Sweep midTest 105 1073741824 1 1 :=
  swept MidD105P74 (by decide +kernel)

lemma MidD110P2 : Rows midTest 110 1073741824 1 1 1 2 :=
  row_ok (n:=3136) MidD110P1 (by decide +kernel)

lemma MidD110P4 : Rows midTest 110 1073741824 1 1 2 3 :=
  row_ok (n:=1152) MidD110P3 (by decide +kernel)

lemma MidD110P6 : Rows midTest 110 1073741824 1 1 3 4 :=
  row_ok (n:=640) MidD110P5 (by decide +kernel)

lemma MidD110P40 : Rows midTest 110 1073741824 1 1 1 3 :=
  Rows.join MidD110P2 MidD110P4

lemma MidD110P41 : Rows midTest 110 1073741824 1 1 3 5 :=
  Rows.join MidD110P6 MidD110P7

lemma MidD110P42 : Rows midTest 110 1073741824 1 1 1 5 :=
  Rows.join MidD110P40 MidD110P41

lemma MidD110P43 : Rows midTest 110 1073741824 1 1 5 7 :=
  Rows.join MidD110P8 MidD110P9

lemma MidD110P44 : Rows midTest 110 1073741824 1 1 8 10 :=
  Rows.join MidD110P11 MidD110P12

lemma MidD110P45 : Rows midTest 110 1073741824 1 1 7 10 :=
  Rows.join MidD110P10 MidD110P44

lemma MidD110P46 : Rows midTest 110 1073741824 1 1 5 10 :=
  Rows.join MidD110P43 MidD110P45

lemma MidD110P47 : Rows midTest 110 1073741824 1 1 1 10 :=
  Rows.join MidD110P42 MidD110P46

lemma MidD110P48 : Rows midTest 110 1073741824 1 1 10 12 :=
  Rows.join MidD110P13 MidD110P14

lemma MidD110P49 : Rows midTest 110 1073741824 1 1 12 14 :=
  Rows.join MidD110P15 MidD110P16

lemma MidD110P50 : Rows midTest 110 1073741824 1 1 10 14 :=
  Rows.join MidD110P48 MidD110P49

lemma MidD110P51 : Rows midTest 110 1073741824 1 1 14 16 :=
  Rows.join MidD110P17 MidD110P18

lemma MidD110P52 : Rows midTest 110 1073741824 1 1 18 22 :=
  Rows.join MidD110P20 MidD110P21

lemma MidD110P53 : Rows midTest 110 1073741824 1 1 16 22 :=
  Rows.join MidD110P19 MidD110P52

lemma MidD110P54 : Rows midTest 110 1073741824 1 1 14 22 :=
  Rows.join MidD110P51 MidD110P53

lemma MidD110P55 : Rows midTest 110 1073741824 1 1 10 22 :=
  Rows.join MidD110P50 MidD110P54

lemma MidD110P56 : Rows midTest 110 1073741824 1 1 1 22 :=
  Rows.join MidD110P47 MidD110P55

lemma MidD110P57 : Rows midTest 110 1073741824 1 1 22 26 :=
  Rows.join MidD110P22 MidD110P23

lemma MidD110P58 : Rows midTest 110 1073741824 1 1 26 31 :=
  Rows.join MidD110P24 MidD110P25

lemma MidD110P59 : Rows midTest 110 1073741824 1 1 22 31 :=
  Rows.join MidD110P57 MidD110P58

lemma MidD110P60 : Rows midTest 110 1073741824 1 1 31 36 :=
  Rows.join MidD110P26 MidD110P27

lemma MidD110P61 : Rows midTest 110 1073741824 1 1 39 47 :=
  Rows.join MidD110P29 MidD110P30

lemma MidD110P62 : Rows midTest 110 1073741824 1 1 36 47 :=
  Rows.join MidD110P28 MidD110P61

lemma MidD110P63 : Rows midTest 110 1073741824 1 1 31 47 :=
  Rows.join MidD110P60 MidD110P62

lemma MidD110P64 : Rows midTest 110 1073741824 1 1 22 47 :=
  Rows.join MidD110P59 MidD110P63

lemma MidD110P65 : Rows midTest 110 1073741824 1 1 47 54 :=
  Rows.join MidD110P31 MidD110P32

lemma MidD110P66 : Rows midTest 110 1073741824 1 1 54 65 :=
  Rows.join MidD110P33 MidD110P34

lemma MidD110P67 : Rows midTest 110 1073741824 1 1 47 65 :=
  Rows.join MidD110P65 MidD110P66

lemma MidD110P68 : Rows midTest 110 1073741824 1 1 65 85 :=
  Rows.join MidD110P35 MidD110P36

lemma MidD110P69 : Rows midTest 110 1073741824 1 1 103 214 :=
  Rows.join MidD110P38 MidD110P39

lemma MidD110P70 : Rows midTest 110 1073741824 1 1 85 214 :=
  Rows.join MidD110P37 MidD110P69

lemma MidD110P71 : Rows midTest 110 1073741824 1 1 65 214 :=
  Rows.join MidD110P68 MidD110P70

lemma MidD110P72 : Rows midTest 110 1073741824 1 1 47 214 :=
  Rows.join MidD110P67 MidD110P71

lemma MidD110P73 : Rows midTest 110 1073741824 1 1 22 214 :=
  Rows.join MidD110P64 MidD110P72

lemma MidD110P74 : Rows midTest 110 1073741824 1 1 1 214 :=
  Rows.join MidD110P56 MidD110P73

lemma MidD110 : Sweep midTest 110 1073741824 1 1 :=
  swept MidD110P74 (by decide +kernel)

lemma MidD130P2 : Rows midTest 130 1073741824 1 1 1 2 :=
  row_ok (n:=2880) MidD130P1 (by decide +kernel)

lemma MidD130P4 : Rows midTest 130 1073741824 1 1 2 3 :=
  row_ok (n:=1024) MidD130P3 (by decide +kernel)

lemma MidD130P6 : Rows midTest 130 1073741824 1 1 3 4 :=
  row_ok (n:=576) MidD130P5 (by decide +kernel)

lemma MidD130P39 : Rows midTest 130 1073741824 1 1 1 3 :=
  Rows.join MidD130P2 MidD130P4

lemma MidD130P40 : Rows midTest 130 1073741824 1 1 3 5 :=
  Rows.join MidD130P6 MidD130P7

lemma MidD130P41 : Rows midTest 130 1073741824 1 1 1 5 :=
  Rows.join MidD130P39 MidD130P40

lemma MidD130P42 : Rows midTest 130 1073741824 1 1 5 7 :=
  Rows.join MidD130P8 MidD130P9

lemma MidD130P43 : Rows midTest 130 1073741824 1 1 7 9 :=
  Rows.join MidD130P10 MidD130P11

lemma MidD130P44 : Rows midTest 130 1073741824 1 1 5 9 :=
  Rows.join MidD130P42 MidD130P43

lemma MidD130P45 : Rows midTest 130 1073741824 1 1 1 9 :=
  Rows.join MidD130P41 MidD130P44

lemma MidD130P46 : Rows midTest 130 1073741824 1 1 9 11 :=
  Rows.join MidD130P12 MidD130P13

lemma MidD130P47 : Rows midTest 130 1073741824 1 1 11 13 :=
  Rows.join MidD130P14 MidD130P15

lemma MidD130P48 : Rows midTest 130 1073741824 1 1 9 13 :=
  Rows.join MidD130P46 MidD130P47

lemma MidD130P49 : Rows midTest 130 1073741824 1 1 13 15 :=
  Rows.join MidD130P16 MidD130P17

lemma MidD130P50 : Rows midTest 130 1073741824 1 1 16 20 :=
  Rows.join MidD130P19 MidD130P20

lemma MidD130P51 : Rows midTest 130 1073741824 1 1 15 20 :=
  Rows.join MidD130P18 MidD130P50

lemma MidD130P52 : Rows midTest 130 1073741824 1 1 13 20 :=
  Rows.join MidD130P49 MidD130P51

lemma MidD130P53 : Rows midTest 130 1073741824 1 1 9 20 :=
  Rows.join MidD130P48 MidD130P52

lemma MidD130P54 : Rows midTest 130 1073741824 1 1 1 20 :=
  Rows.join MidD130P45 MidD130P53

lemma MidD130P55 : Rows midTest 130 1073741824 1 1 20 23 :=
  Rows.join MidD130P21 MidD130P22

lemma MidD130P56 : Rows midTest 130 1073741824 1 1 23 28 :=
  Rows.join MidD130P23 MidD130P24

lemma MidD130P57 : Rows midTest 130 1073741824 1 1 20 28 :=
  Rows.join MidD130P55 MidD130P56

lemma MidD130P58 : Rows midTest 130 1073741824 1 1 28 32 :=
  Rows.join MidD130P25 MidD130P26

lemma MidD130P59 : Rows midTest 130 1073741824 1 1 35 44 :=
  Rows.join MidD130P28 MidD130P29

lemma MidD130P60 : Rows midTest 130 1073741824 1 1 32 44 :=
  Rows.join MidD130P27 MidD130P59

lemma MidD130P61 : Rows midTest 130 1073741824 1 1 28 44 :=
  Rows.join MidD130P58 MidD130P60

lemma MidD130P62 : Rows midTest 130 1073741824 1 1 20 44 :=
  Rows.join MidD130P57 MidD130P61

lemma MidD130P63 : Rows midTest 130 1073741824 1 1 44 51 :=
  Rows.join MidD130P30 MidD130P31

lemma MidD130P64 : Rows midTest 130 1073741824 1 1 51 62 :=
  Rows.join MidD130P32 MidD130P33

lemma MidD130P65 : Rows midTest 130 1073741824 1 1 44 62 :=
  Rows.join MidD130P63 MidD130P64

lemma MidD130P66 : Rows midTest 130 1073741824 1 1 62 81 :=
  Rows.join MidD130P34 MidD130P35

lemma MidD130P67 : Rows midTest 130 1073741824 1 1 98 203 :=
  Rows.join MidD130P37 MidD130P38

lemma MidD130P68 : Rows midTest 130 1073741824 1 1 81 203 :=
  Rows.join MidD130P36 MidD130P67

lemma MidD130P69 : Rows midTest 130 1073741824 1 1 62 203 :=
  Rows.join MidD130P66 MidD130P68

lemma MidD130P70 : Rows midTest 130 1073741824 1 1 44 203 :=
  Rows.join MidD130P65 MidD130P69

lemma MidD130P71 : Rows midTest 130 1073741824 1 1 20 203 :=
  Rows.join MidD130P62 MidD130P70

lemma MidD130P72 : Rows midTest 130 1073741824 1 1 1 203 :=
  Rows.join MidD130P54 MidD130P71

lemma MidD130 : Sweep midTest 130 1073741824 1 1 :=
  swept MidD130P72 (by decide +kernel)

lemma MidD143P2 : Rows midTest 143 1073741824 1 1 1 2 :=
  row_ok (n:=2752) MidD143P1 (by decide +kernel)

lemma MidD143P4 : Rows midTest 143 1073741824 1 1 2 3 :=
  row_ok (n:=1024) MidD143P3 (by decide +kernel)

lemma MidD143P6 : Rows midTest 143 1073741824 1 1 3 4 :=
  row_ok (n:=576) MidD143P5 (by decide +kernel)

lemma MidD143P39 : Rows midTest 143 1073741824 1 1 1 3 :=
  Rows.join MidD143P2 MidD143P4

lemma MidD143P40 : Rows midTest 143 1073741824 1 1 3 5 :=
  Rows.join MidD143P6 MidD143P7

lemma MidD143P41 : Rows midTest 143 1073741824 1 1 1 5 :=
  Rows.join MidD143P39 MidD143P40

lemma MidD143P42 : Rows midTest 143 1073741824 1 1 5 7 :=
  Rows.join MidD143P8 MidD143P9

lemma MidD143P43 : Rows midTest 143 1073741824 1 1 7 9 :=
  Rows.join MidD143P10 MidD143P11

lemma MidD143P44 : Rows midTest 143 1073741824 1 1 5 9 :=
  Rows.join MidD143P42 MidD143P43

lemma MidD143P45 : Rows midTest 143 1073741824 1 1 1 9 :=
  Rows.join MidD143P41 MidD143P44

lemma MidD143P46 : Rows midTest 143 1073741824 1 1 9 11 :=
  Rows.join MidD143P12 MidD143P13

lemma MidD143P47 : Rows midTest 143 1073741824 1 1 11 13 :=
  Rows.join MidD143P14 MidD143P15

lemma MidD143P48 : Rows midTest 143 1073741824 1 1 9 13 :=
  Rows.join MidD143P46 MidD143P47

lemma MidD143P49 : Rows midTest 143 1073741824 1 1 13 15 :=
  Rows.join MidD143P16 MidD143P17

lemma MidD143P50 : Rows midTest 143 1073741824 1 1 16 20 :=
  Rows.join MidD143P19 MidD143P20

lemma MidD143P51 : Rows midTest 143 1073741824 1 1 15 20 :=
  Rows.join MidD143P18 MidD143P50

lemma MidD143P52 : Rows midTest 143 1073741824 1 1 13 20 :=
  Rows.join MidD143P49 MidD143P51

lemma MidD143P53 : Rows midTest 143 1073741824 1 1 9 20 :=
  Rows.join MidD143P48 MidD143P52

lemma MidD143P54 : Rows midTest 143 1073741824 1 1 1 20 :=
  Rows.join MidD143P45 MidD143P53

lemma MidD143P55 : Rows midTest 143 1073741824 1 1 20 24 :=
  Rows.join MidD143P21 MidD143P22

lemma MidD143P56 : Rows midTest 143 1073741824 1 1 24 28 :=
  Rows.join MidD143P23 MidD143P24

lemma MidD143P57 : Rows midTest 143 1073741824 1 1 20 28 :=
  Rows.join MidD143P55 MidD143P56

lemma MidD143P58 : Rows midTest 143 1073741824 1 1 28 33 :=
  Rows.join MidD143P25 MidD143P26

lemma MidD143P59 : Rows midTest 143 1073741824 1 1 36 43 :=
  Rows.join MidD143P28 MidD143P29

lemma MidD143P60 : Rows midTest 143 1073741824 1 1 33 43 :=
  Rows.join MidD143P27 MidD143P59

lemma MidD143P61 : Rows midTest 143 1073741824 1 1 28 43 :=
  Rows.join MidD143P58 MidD143P60

lemma MidD143P62 : Rows midTest 143 1073741824 1 1 20 43 :=
  Rows.join MidD143P57 MidD143P61

lemma MidD143P63 : Rows midTest 143 1073741824 1 1 43 49 :=
  Rows.join MidD143P30 MidD143P31

lemma MidD143P64 : Rows midTest 143 1073741824 1 1 49 60 :=
  Rows.join MidD143P32 MidD143P33

lemma MidD143P65 : Rows midTest 143 1073741824 1 1 43 60 :=
  Rows.join MidD143P63 MidD143P64

lemma MidD143P66 : Rows midTest 143 1073741824 1 1 60 78 :=
  Rows.join MidD143P34 MidD143P35

lemma MidD143P67 : Rows midTest 143 1073741824 1 1 95 196 :=
  Rows.join MidD143P37 MidD143P38

lemma MidD143P68 : Rows midTest 143 1073741824 1 1 78 196 :=
  Rows.join MidD143P36 MidD143P67

lemma MidD143P69 : Rows midTest 143 1073741824 1 1 60 196 :=
  Rows.join MidD143P66 MidD143P68

lemma MidD143P70 : Rows midTest 143 1073741824 1 1 43 196 :=
  Rows.join MidD143P65 MidD143P69

lemma MidD143P71 : Rows midTest 143 1073741824 1 1 20 196 :=
  Rows.join MidD143P62 MidD143P70

lemma MidD143P72 : Rows midTest 143 1073741824 1 1 1 196 :=
  Rows.join MidD143P54 MidD143P71

lemma MidD143 : Sweep midTest 143 1073741824 1 1 :=
  swept MidD143P72 (by decide +kernel)

lemma MidD154P2 : Rows midTest 154 1073741824 1 1 1 2 :=
  row_ok (n:=2688) MidD154P1 (by decide +kernel)

lemma MidD154P4 : Rows midTest 154 1073741824 1 1 2 3 :=
  row_ok (n:=960) MidD154P3 (by decide +kernel)

lemma MidD154P36 : Rows midTest 154 1073741824 1 1 1 3 :=
  Rows.join MidD154P2 MidD154P4

lemma MidD154P37 : Rows midTest 154 1073741824 1 1 3 5 :=
  Rows.join MidD154P5 MidD154P6

lemma MidD154P38 : Rows midTest 154 1073741824 1 1 1 5 :=
  Rows.join MidD154P36 MidD154P37

lemma MidD154P39 : Rows midTest 154 1073741824 1 1 5 7 :=
  Rows.join MidD154P7 MidD154P8

lemma MidD154P40 : Rows midTest 154 1073741824 1 1 7 9 :=
  Rows.join MidD154P9 MidD154P10

lemma MidD154P41 : Rows midTest 154 1073741824 1 1 5 9 :=
  Rows.join MidD154P39 MidD154P40

lemma MidD154P42 : Rows midTest 154 1073741824 1 1 1 9 :=
  Rows.join MidD154P38 MidD154P41

lemma MidD154P43 : Rows midTest 154 1073741824 1 1 9 11 :=
  Rows.join MidD154P11 MidD154P12

lemma MidD154P44 : Rows midTest 154 1073741824 1 1 11 13 :=
  Rows.join MidD154P13 MidD154P14

lemma MidD154P45 : Rows midTest 154 1073741824 1 1 9 13 :=
  Rows.join MidD154P43 MidD154P44

lemma MidD154P46 : Rows midTest 154 1073741824 1 1 13 15 :=
  Rows.join MidD154P15 MidD154P16

lemma MidD154P47 : Rows midTest 154 1073741824 1 1 15 19 :=
  Rows.join MidD154P17 MidD154P18

lemma MidD154P48 : Rows midTest 154 1073741824 1 1 13 19 :=
  Rows.join MidD154P46 MidD154P47

lemma MidD154P49 : Rows midTest 154 1073741824 1 1 9 19 :=
  Rows.join MidD154P45 MidD154P48

lemma MidD154P50 : Rows midTest 154 1073741824 1 1 1 19 :=
  Rows.join MidD154P42 MidD154P49

lemma MidD154P51 : Rows midTest 154 1073741824 1 1 19 23 :=
  Rows.join MidD154P19 MidD154P20

lemma MidD154P52 : Rows midTest 154 1073741824 1 1 23 28 :=
  Rows.join MidD154P21 MidD154P22

lemma MidD154P53 : Rows midTest 154 1073741824 1 1 19 28 :=
  Rows.join MidD154P51 MidD154P52

lemma MidD154P54 : Rows midTest 154 1073741824 1 1 28 33 :=
  Rows.join MidD154P23 MidD154P24

lemma MidD154P55 : Rows midTest 154 1073741824 1 1 33 42 :=
  Rows.join MidD154P25 MidD154P26

lemma MidD154P56 : Rows midTest 154 1073741824 1 1 28 42 :=
  Rows.join MidD154P54 MidD154P55

lemma MidD154P57 : Rows midTest 154 1073741824 1 1 19 42 :=
  Rows.join MidD154P53 MidD154P56

lemma MidD154P58 : Rows midTest 154 1073741824 1 1 42 48 :=
  Rows.join MidD154P27 MidD154P28

lemma MidD154P59 : Rows midTest 154 1073741824 1 1 48 58 :=
  Rows.join MidD154P29 MidD154P30

lemma MidD154P60 : Rows midTest 154 1073741824 1 1 42 58 :=
  Rows.join MidD154P58 MidD154P59

lemma MidD154P61 : Rows midTest 154 1073741824 1 1 58 76 :=
  Rows.join MidD154P31 MidD154P32

lemma MidD154P62 : Rows midTest 154 1073741824 1 1 92 192 :=
  Rows.join MidD154P34 MidD154P35

lemma MidD154P63 : Rows midTest 154 1073741824 1 1 76 192 :=
  Rows.join MidD154P33 MidD154P62

lemma MidD154P64 : Rows midTest 154 1073741824 1 1 58 192 :=
  Rows.join MidD154P61 MidD154P63

lemma MidD154P65 : Rows midTest 154 1073741824 1 1 42 192 :=
  Rows.join MidD154P60 MidD154P64

lemma MidD154P66 : Rows midTest 154 1073741824 1 1 19 192 :=
  Rows.join MidD154P57 MidD154P65

lemma MidD154P67 : Rows midTest 154 1073741824 1 1 1 192 :=
  Rows.join MidD154P50 MidD154P66

lemma MidD154 : Sweep midTest 154 1073741824 1 1 :=
  swept MidD154P67 (by decide +kernel)

lemma MidD165P2 : Rows midTest 165 1073741824 1 1 1 2 :=
  row_ok (n:=2560) MidD165P1 (by decide +kernel)

lemma MidD165P4 : Rows midTest 165 1073741824 1 1 2 3 :=
  row_ok (n:=960) MidD165P3 (by decide +kernel)

lemma MidD165P37 : Rows midTest 165 1073741824 1 1 1 3 :=
  Rows.join MidD165P2 MidD165P4

lemma MidD165P38 : Rows midTest 165 1073741824 1 1 3 5 :=
  Rows.join MidD165P5 MidD165P6

lemma MidD165P39 : Rows midTest 165 1073741824 1 1 1 5 :=
  Rows.join MidD165P37 MidD165P38

lemma MidD165P40 : Rows midTest 165 1073741824 1 1 5 7 :=
  Rows.join MidD165P7 MidD165P8

lemma MidD165P41 : Rows midTest 165 1073741824 1 1 7 9 :=
  Rows.join MidD165P9 MidD165P10

lemma MidD165P42 : Rows midTest 165 1073741824 1 1 5 9 :=
  Rows.join MidD165P40 MidD165P41

lemma MidD165P43 : Rows midTest 165 1073741824 1 1 1 9 :=
  Rows.join MidD165P39 MidD165P42

lemma MidD165P44 : Rows midTest 165 1073741824 1 1 9 11 :=
  Rows.join MidD165P11 MidD165P12

lemma MidD165P45 : Rows midTest 165 1073741824 1 1 11 13 :=
  Rows.join MidD165P13 MidD165P14

lemma MidD165P46 : Rows midTest 165 1073741824 1 1 9 13 :=
  Rows.join MidD165P44 MidD165P45

lemma MidD165P47 : Rows midTest 165 1073741824 1 1 13 15 :=
  Rows.join MidD165P15 MidD165P16

lemma MidD165P48 : Rows midTest 165 1073741824 1 1 16 20 :=
  Rows.join MidD165P18 MidD165P19

lemma MidD165P49 : Rows midTest 165 1073741824 1 1 15 20 :=
  Rows.join MidD165P17 MidD165P48

lemma MidD165P50 : Rows midTest 165 1073741824 1 1 13 20 :=
  Rows.join MidD165P47 MidD165P49

lemma MidD165P51 : Rows midTest 165 1073741824 1 1 9 20 :=
  Rows.join MidD165P46 MidD165P50

lemma MidD165P52 : Rows midTest 165 1073741824 1 1 1 20 :=
  Rows.join MidD165P43 MidD165P51

lemma MidD165P53 : Rows midTest 165 1073741824 1 1 20 24 :=
  Rows.join MidD165P20 MidD165P21

lemma MidD165P54 : Rows midTest 165 1073741824 1 1 24 28 :=
  Rows.join MidD165P22 MidD165P23

lemma MidD165P55 : Rows midTest 165 1073741824 1 1 20 28 :=
  Rows.join MidD165P53 MidD165P54

lemma MidD165P56 : Rows midTest 165 1073741824 1 1 28 33 :=
  Rows.join MidD165P24 MidD165P25

lemma MidD165P57 : Rows midTest 165 1073741824 1 1 33 41 :=
  Rows.join MidD165P26 MidD165P27

lemma MidD165P58 : Rows midTest 165 1073741824 1 1 28 41 :=
  Rows.join MidD165P56 MidD165P57

lemma MidD165P59 : Rows midTest 165 1073741824 1 1 20 41 :=
  Rows.join MidD165P55 MidD165P58

lemma MidD165P60 : Rows midTest 165 1073741824 1 1 41 47 :=
  Rows.join MidD165P28 MidD165P29

lemma MidD165P61 : Rows midTest 165 1073741824 1 1 47 57 :=
  Rows.join MidD165P30 MidD165P31

lemma MidD165P62 : Rows midTest 165 1073741824 1 1 41 57 :=
  Rows.join MidD165P60 MidD165P61

lemma MidD165P63 : Rows midTest 165 1073741824 1 1 57 75 :=
  Rows.join MidD165P32 MidD165P33

lemma MidD165P64 : Rows midTest 165 1073741824 1 1 90 187 :=
  Rows.join MidD165P35 MidD165P36

lemma MidD165P65 : Rows midTest 165 1073741824 1 1 75 187 :=
  Rows.join MidD165P34 MidD165P64

lemma MidD165P66 : Rows midTest 165 1073741824 1 1 57 187 :=
  Rows.join MidD165P63 MidD165P65

lemma MidD165P67 : Rows midTest 165 1073741824 1 1 41 187 :=
  Rows.join MidD165P62 MidD165P66

lemma MidD165P68 : Rows midTest 165 1073741824 1 1 20 187 :=
  Rows.join MidD165P59 MidD165P67

lemma MidD165P69 : Rows midTest 165 1073741824 1 1 1 187 :=
  Rows.join MidD165P52 MidD165P68

lemma MidD165 : Sweep midTest 165 1073741824 1 1 :=
  swept MidD165P69 (by decide +kernel)

lemma MidD182P2 : Rows midTest 182 1073741824 1 1 1 2 :=
  row_ok (n:=2432) MidD182P1 (by decide +kernel)

lemma MidD182P4 : Rows midTest 182 1073741824 1 1 2 3 :=
  row_ok (n:=896) MidD182P3 (by decide +kernel)

lemma MidD182P37 : Rows midTest 182 1073741824 1 1 1 3 :=
  Rows.join MidD182P2 MidD182P4

lemma MidD182P38 : Rows midTest 182 1073741824 1 1 3 5 :=
  Rows.join MidD182P5 MidD182P6

lemma MidD182P39 : Rows midTest 182 1073741824 1 1 1 5 :=
  Rows.join MidD182P37 MidD182P38

lemma MidD182P40 : Rows midTest 182 1073741824 1 1 5 7 :=
  Rows.join MidD182P7 MidD182P8

lemma MidD182P41 : Rows midTest 182 1073741824 1 1 7 9 :=
  Rows.join MidD182P9 MidD182P10

lemma MidD182P42 : Rows midTest 182 1073741824 1 1 5 9 :=
  Rows.join MidD182P40 MidD182P41

lemma MidD182P43 : Rows midTest 182 1073741824 1 1 1 9 :=
  Rows.join MidD182P39 MidD182P42

lemma MidD182P44 : Rows midTest 182 1073741824 1 1 9 11 :=
  Rows.join MidD182P11 MidD182P12

lemma MidD182P45 : Rows midTest 182 1073741824 1 1 11 13 :=
  Rows.join MidD182P13 MidD182P14

lemma MidD182P46 : Rows midTest 182 1073741824 1 1 9 13 :=
  Rows.join MidD182P44 MidD182P45

lemma MidD182P47 : Rows midTest 182 1073741824 1 1 13 15 :=
  Rows.join MidD182P15 MidD182P16

lemma MidD182P48 : Rows midTest 182 1073741824 1 1 16 20 :=
  Rows.join MidD182P18 MidD182P19

lemma MidD182P49 : Rows midTest 182 1073741824 1 1 15 20 :=
  Rows.join MidD182P17 MidD182P48

lemma MidD182P50 : Rows midTest 182 1073741824 1 1 13 20 :=
  Rows.join MidD182P47 MidD182P49

lemma MidD182P51 : Rows midTest 182 1073741824 1 1 9 20 :=
  Rows.join MidD182P46 MidD182P50

lemma MidD182P52 : Rows midTest 182 1073741824 1 1 1 20 :=
  Rows.join MidD182P43 MidD182P51

lemma MidD182P53 : Rows midTest 182 1073741824 1 1 20 24 :=
  Rows.join MidD182P20 MidD182P21

lemma MidD182P54 : Rows midTest 182 1073741824 1 1 24 28 :=
  Rows.join MidD182P22 MidD182P23

lemma MidD182P55 : Rows midTest 182 1073741824 1 1 20 28 :=
  Rows.join MidD182P53 MidD182P54

lemma MidD182P56 : Rows midTest 182 1073741824 1 1 28 33 :=
  Rows.join MidD182P24 MidD182P25

lemma MidD182P57 : Rows midTest 182 1073741824 1 1 33 39 :=
  Rows.join MidD182P26 MidD182P27

lemma MidD182P58 : Rows midTest 182 1073741824 1 1 28 39 :=
  Rows.join MidD182P56 MidD182P57

lemma MidD182P59 : Rows midTest 182 1073741824 1 1 20 39 :=
  Rows.join MidD182P55 MidD182P58

lemma MidD182P60 : Rows midTest 182 1073741824 1 1 39 46 :=
  Rows.join MidD182P28 MidD182P29

lemma MidD182P61 : Rows midTest 182 1073741824 1 1 46 55 :=
  Rows.join MidD182P30 MidD182P31

lemma MidD182P62 : Rows midTest 182 1073741824 1 1 39 55 :=
  Rows.join MidD182P60 MidD182P61

lemma MidD182P63 : Rows midTest 182 1073741824 1 1 55 72 :=
  Rows.join MidD182P32 MidD182P33

lemma MidD182P64 : Rows midTest 182 1073741824 1 1 87 181 :=
  Rows.join MidD182P35 MidD182P36

lemma MidD182P65 : Rows midTest 182 1073741824 1 1 72 181 :=
  Rows.join MidD182P34 MidD182P64

lemma MidD182P66 : Rows midTest 182 1073741824 1 1 55 181 :=
  Rows.join MidD182P63 MidD182P65

lemma MidD182P67 : Rows midTest 182 1073741824 1 1 39 181 :=
  Rows.join MidD182P62 MidD182P66

lemma MidD182P68 : Rows midTest 182 1073741824 1 1 20 181 :=
  Rows.join MidD182P59 MidD182P67

lemma MidD182P69 : Rows midTest 182 1073741824 1 1 1 181 :=
  Rows.join MidD182P52 MidD182P68

lemma MidD182 : Sweep midTest 182 1073741824 1 1 :=
  swept MidD182P69 (by decide +kernel)

lemma MidD195P2 : Rows midTest 195 1073741824 1 1 1 2 :=
  row_ok (n:=2368) MidD195P1 (by decide +kernel)

lemma MidD195P4 : Rows midTest 195 1073741824 1 1 2 3 :=
  row_ok (n:=832) MidD195P3 (by decide +kernel)

lemma MidD195P35 : Rows midTest 195 1073741824 1 1 1 3 :=
  Rows.join MidD195P2 MidD195P4

lemma MidD195P36 : Rows midTest 195 1073741824 1 1 3 5 :=
  Rows.join MidD195P5 MidD195P6

lemma MidD195P37 : Rows midTest 195 1073741824 1 1 1 5 :=
  Rows.join MidD195P35 MidD195P36

lemma MidD195P38 : Rows midTest 195 1073741824 1 1 5 7 :=
  Rows.join MidD195P7 MidD195P8

lemma MidD195P39 : Rows midTest 195 1073741824 1 1 7 9 :=
  Rows.join MidD195P9 MidD195P10

lemma MidD195P40 : Rows midTest 195 1073741824 1 1 5 9 :=
  Rows.join MidD195P38 MidD195P39

lemma MidD195P41 : Rows midTest 195 1073741824 1 1 1 9 :=
  Rows.join MidD195P37 MidD195P40

lemma MidD195P42 : Rows midTest 195 1073741824 1 1 9 11 :=
  Rows.join MidD195P11 MidD195P12

lemma MidD195P43 : Rows midTest 195 1073741824 1 1 11 13 :=
  Rows.join MidD195P13 MidD195P14

lemma MidD195P44 : Rows midTest 195 1073741824 1 1 9 13 :=
  Rows.join MidD195P42 MidD195P43

lemma MidD195P45 : Rows midTest 195 1073741824 1 1 13 16 :=
  Rows.join MidD195P15 MidD195P16

lemma MidD195P46 : Rows midTest 195 1073741824 1 1 16 20 :=
  Rows.join MidD195P17 MidD195P18

lemma MidD195P47 : Rows midTest 195 1073741824 1 1 13 20 :=
  Rows.join MidD195P45 MidD195P46

lemma MidD195P48 : Rows midTest 195 1073741824 1 1 9 20 :=
  Rows.join MidD195P44 MidD195P47

lemma MidD195P49 : Rows midTest 195 1073741824 1 1 1 20 :=
  Rows.join MidD195P41 MidD195P48

lemma MidD195P50 : Rows midTest 195 1073741824 1 1 20 24 :=
  Rows.join MidD195P19 MidD195P20

lemma MidD195P51 : Rows midTest 195 1073741824 1 1 24 28 :=
  Rows.join MidD195P21 MidD195P22

lemma MidD195P52 : Rows midTest 195 1073741824 1 1 20 28 :=
  Rows.join MidD195P50 MidD195P51

lemma MidD195P53 : Rows midTest 195 1073741824 1 1 28 34 :=
  Rows.join MidD195P23 MidD195P24

lemma MidD195P54 : Rows midTest 195 1073741824 1 1 34 41 :=
  Rows.join MidD195P25 MidD195P26

lemma MidD195P55 : Rows midTest 195 1073741824 1 1 28 41 :=
  Rows.join MidD195P53 MidD195P54

lemma MidD195P56 : Rows midTest 195 1073741824 1 1 20 41 :=
  Rows.join MidD195P52 MidD195P55

lemma MidD195P57 : Rows midTest 195 1073741824 1 1 41 49 :=
  Rows.join MidD195P27 MidD195P28

lemma MidD195P58 : Rows midTest 195 1073741824 1 1 49 61 :=
  Rows.join MidD195P29 MidD195P30

lemma MidD195P59 : Rows midTest 195 1073741824 1 1 41 61 :=
  Rows.join MidD195P57 MidD195P58

lemma MidD195P60 : Rows midTest 195 1073741824 1 1 61 85 :=
  Rows.join MidD195P31 MidD195P32

lemma MidD195P61 : Rows midTest 195 1073741824 1 1 85 177 :=
  Rows.join MidD195P33 MidD195P34

lemma MidD195P62 : Rows midTest 195 1073741824 1 1 61 177 :=
  Rows.join MidD195P60 MidD195P61

lemma MidD195P63 : Rows midTest 195 1073741824 1 1 41 177 :=
  Rows.join MidD195P59 MidD195P62

lemma MidD195P64 : Rows midTest 195 1073741824 1 1 20 177 :=
  Rows.join MidD195P56 MidD195P63

lemma MidD195P65 : Rows midTest 195 1073741824 1 1 1 177 :=
  Rows.join MidD195P49 MidD195P64

lemma MidD195 : Sweep midTest 195 1073741824 1 1 :=
  swept MidD195P65 (by decide +kernel)

lemma MidD210P2 : Rows midTest 210 1073741824 1 1 1 2 :=
  row_ok (n:=2304) MidD210P1 (by decide +kernel)

lemma MidD210P4 : Rows midTest 210 1073741824 1 1 2 3 :=
  row_ok (n:=832) MidD210P3 (by decide +kernel)

lemma MidD210P36 : Rows midTest 210 1073741824 1 1 1 3 :=
  Rows.join MidD210P2 MidD210P4

lemma MidD210P37 : Rows midTest 210 1073741824 1 1 3 5 :=
  Rows.join MidD210P5 MidD210P6

lemma MidD210P38 : Rows midTest 210 1073741824 1 1 1 5 :=
  Rows.join MidD210P36 MidD210P37

lemma MidD210P39 : Rows midTest 210 1073741824 1 1 5 7 :=
  Rows.join MidD210P7 MidD210P8

lemma MidD210P40 : Rows midTest 210 1073741824 1 1 7 9 :=
  Rows.join MidD210P9 MidD210P10

lemma MidD210P41 : Rows midTest 210 1073741824 1 1 5 9 :=
  Rows.join MidD210P39 MidD210P40

lemma MidD210P42 : Rows midTest 210 1073741824 1 1 1 9 :=
  Rows.join MidD210P38 MidD210P41

lemma MidD210P43 : Rows midTest 210 1073741824 1 1 9 11 :=
  Rows.join MidD210P11 MidD210P12

lemma MidD210P44 : Rows midTest 210 1073741824 1 1 11 13 :=
  Rows.join MidD210P13 MidD210P14

lemma MidD210P45 : Rows midTest 210 1073741824 1 1 9 13 :=
  Rows.join MidD210P43 MidD210P44

lemma MidD210P46 : Rows midTest 210 1073741824 1 1 13 15 :=
  Rows.join MidD210P15 MidD210P16

lemma MidD210P47 : Rows midTest 210 1073741824 1 1 15 18 :=
  Rows.join MidD210P17 MidD210P18

lemma MidD210P48 : Rows midTest 210 1073741824 1 1 13 18 :=
  Rows.join MidD210P46 MidD210P47

lemma MidD210P49 : Rows midTest 210 1073741824 1 1 9 18 :=
  Rows.join MidD210P45 MidD210P48

lemma MidD210P50 : Rows midTest 210 1073741824 1 1 1 18 :=
  Rows.join MidD210P42 MidD210P49

lemma MidD210P51 : Rows midTest 210 1073741824 1 1 18 22 :=
  Rows.join MidD210P19 MidD210P20

lemma MidD210P52 : Rows midTest 210 1073741824 1 1 22 26 :=
  Rows.join MidD210P21 MidD210P22

lemma MidD210P53 : Rows midTest 210 1073741824 1 1 18 26 :=
  Rows.join MidD210P51 MidD210P52

lemma MidD210P54 : Rows midTest 210 1073741824 1 1 26 30 :=
  Rows.join MidD210P23 MidD210P24

lemma MidD210P55 : Rows midTest 210 1073741824 1 1 30 38 :=
  Rows.join MidD210P25 MidD210P26

lemma MidD210P56 : Rows midTest 210 1073741824 1 1 26 38 :=
  Rows.join MidD210P54 MidD210P55

lemma MidD210P57 : Rows midTest 210 1073741824 1 1 18 38 :=
  Rows.join MidD210P53 MidD210P56

lemma MidD210P58 : Rows midTest 210 1073741824 1 1 38 44 :=
  Rows.join MidD210P27 MidD210P28

lemma MidD210P59 : Rows midTest 210 1073741824 1 1 44 53 :=
  Rows.join MidD210P29 MidD210P30

lemma MidD210P60 : Rows midTest 210 1073741824 1 1 38 53 :=
  Rows.join MidD210P58 MidD210P59

lemma MidD210P61 : Rows midTest 210 1073741824 1 1 53 69 :=
  Rows.join MidD210P31 MidD210P32

lemma MidD210P62 : Rows midTest 210 1073741824 1 1 83 173 :=
  Rows.join MidD210P34 MidD210P35

lemma MidD210P63 : Rows midTest 210 1073741824 1 1 69 173 :=
  Rows.join MidD210P33 MidD210P62

lemma MidD210P64 : Rows midTest 210 1073741824 1 1 53 173 :=
  Rows.join MidD210P61 MidD210P63

lemma MidD210P65 : Rows midTest 210 1073741824 1 1 38 173 :=
  Rows.join MidD210P60 MidD210P64

lemma MidD210P66 : Rows midTest 210 1073741824 1 1 18 173 :=
  Rows.join MidD210P57 MidD210P65

lemma MidD210P67 : Rows midTest 210 1073741824 1 1 1 173 :=
  Rows.join MidD210P50 MidD210P66

lemma MidD210 : Sweep midTest 210 1073741824 1 1 :=
  swept MidD210P67 (by decide +kernel)

lemma MidD231P2 : Rows midTest 231 1073741824 1 1 1 2 :=
  row_ok (n:=2176) MidD231P1 (by decide +kernel)

lemma MidD231P4 : Rows midTest 231 1073741824 1 1 2 3 :=
  row_ok (n:=768) MidD231P3 (by decide +kernel)

lemma MidD231P35 : Rows midTest 231 1073741824 1 1 1 3 :=
  Rows.join MidD231P2 MidD231P4

lemma MidD231P36 : Rows midTest 231 1073741824 1 1 3 5 :=
  Rows.join MidD231P5 MidD231P6

lemma MidD231P37 : Rows midTest 231 1073741824 1 1 1 5 :=
  Rows.join MidD231P35 MidD231P36

lemma MidD231P38 : Rows midTest 231 1073741824 1 1 5 7 :=
  Rows.join MidD231P7 MidD231P8

lemma MidD231P39 : Rows midTest 231 1073741824 1 1 7 9 :=
  Rows.join MidD231P9 MidD231P10

lemma MidD231P40 : Rows midTest 231 1073741824 1 1 5 9 :=
  Rows.join MidD231P38 MidD231P39

lemma MidD231P41 : Rows midTest 231 1073741824 1 1 1 9 :=
  Rows.join MidD231P37 MidD231P40

lemma MidD231P42 : Rows midTest 231 1073741824 1 1 9 11 :=
  Rows.join MidD231P11 MidD231P12

lemma MidD231P43 : Rows midTest 231 1073741824 1 1 11 13 :=
  Rows.join MidD231P13 MidD231P14

lemma MidD231P44 : Rows midTest 231 1073741824 1 1 9 13 :=
  Rows.join MidD231P42 MidD231P43

lemma MidD231P45 : Rows midTest 231 1073741824 1 1 13 16 :=
  Rows.join MidD231P15 MidD231P16

lemma MidD231P46 : Rows midTest 231 1073741824 1 1 16 20 :=
  Rows.join MidD231P17 MidD231P18

lemma MidD231P47 : Rows midTest 231 1073741824 1 1 13 20 :=
  Rows.join MidD231P45 MidD231P46

lemma MidD231P48 : Rows midTest 231 1073741824 1 1 9 20 :=
  Rows.join MidD231P44 MidD231P47

lemma MidD231P49 : Rows midTest 231 1073741824 1 1 1 20 :=
  Rows.join MidD231P41 MidD231P48

lemma MidD231P50 : Rows midTest 231 1073741824 1 1 20 24 :=
  Rows.join MidD231P19 MidD231P20

lemma MidD231P51 : Rows midTest 231 1073741824 1 1 24 28 :=
  Rows.join MidD231P21 MidD231P22

lemma MidD231P52 : Rows midTest 231 1073741824 1 1 20 28 :=
  Rows.join MidD231P50 MidD231P51

lemma MidD231P53 : Rows midTest 231 1073741824 1 1 28 34 :=
  Rows.join MidD231P23 MidD231P24

lemma MidD231P54 : Rows midTest 231 1073741824 1 1 34 39 :=
  Rows.join MidD231P25 MidD231P26

lemma MidD231P55 : Rows midTest 231 1073741824 1 1 28 39 :=
  Rows.join MidD231P53 MidD231P54

lemma MidD231P56 : Rows midTest 231 1073741824 1 1 20 39 :=
  Rows.join MidD231P52 MidD231P55

lemma MidD231P57 : Rows midTest 231 1073741824 1 1 39 46 :=
  Rows.join MidD231P27 MidD231P28

lemma MidD231P58 : Rows midTest 231 1073741824 1 1 46 58 :=
  Rows.join MidD231P29 MidD231P30

lemma MidD231P59 : Rows midTest 231 1073741824 1 1 39 58 :=
  Rows.join MidD231P57 MidD231P58

lemma MidD231P60 : Rows midTest 231 1073741824 1 1 58 81 :=
  Rows.join MidD231P31 MidD231P32

lemma MidD231P61 : Rows midTest 231 1073741824 1 1 81 167 :=
  Rows.join MidD231P33 MidD231P34

lemma MidD231P62 : Rows midTest 231 1073741824 1 1 58 167 :=
  Rows.join MidD231P60 MidD231P61

lemma MidD231P63 : Rows midTest 231 1073741824 1 1 39 167 :=
  Rows.join MidD231P59 MidD231P62

lemma MidD231P64 : Rows midTest 231 1073741824 1 1 20 167 :=
  Rows.join MidD231P56 MidD231P63

lemma MidD231P65 : Rows midTest 231 1073741824 1 1 1 167 :=
  Rows.join MidD231P49 MidD231P64

lemma MidD231 : Sweep midTest 231 1073741824 1 1 :=
  swept MidD231P65 (by decide +kernel)

lemma MidD273P2 : Rows midTest 273 1073741824 1 1 1 2 :=
  row_ok (n:=1984) MidD273P1 (by decide +kernel)

lemma MidD273P4 : Rows midTest 273 1073741824 1 1 2 3 :=
  row_ok (n:=704) MidD273P3 (by decide +kernel)

lemma MidD273P34 : Rows midTest 273 1073741824 1 1 2 4 :=
  Rows.join MidD273P4 MidD273P5

lemma MidD273P35 : Rows midTest 273 1073741824 1 1 1 4 :=
  Rows.join MidD273P2 MidD273P34

lemma MidD273P36 : Rows midTest 273 1073741824 1 1 4 6 :=
  Rows.join MidD273P6 MidD273P7

lemma MidD273P37 : Rows midTest 273 1073741824 1 1 6 8 :=
  Rows.join MidD273P8 MidD273P9

lemma MidD273P38 : Rows midTest 273 1073741824 1 1 4 8 :=
  Rows.join MidD273P36 MidD273P37

lemma MidD273P39 : Rows midTest 273 1073741824 1 1 1 8 :=
  Rows.join MidD273P35 MidD273P38

lemma MidD273P40 : Rows midTest 273 1073741824 1 1 8 10 :=
  Rows.join MidD273P10 MidD273P11

lemma MidD273P41 : Rows midTest 273 1073741824 1 1 10 12 :=
  Rows.join MidD273P12 MidD273P13

lemma MidD273P42 : Rows midTest 273 1073741824 1 1 8 12 :=
  Rows.join MidD273P40 MidD273P41

lemma MidD273P43 : Rows midTest 273 1073741824 1 1 12 14 :=
  Rows.join MidD273P14 MidD273P15

lemma MidD273P44 : Rows midTest 273 1073741824 1 1 14 18 :=
  Rows.join MidD273P16 MidD273P17

lemma MidD273P45 : Rows midTest 273 1073741824 1 1 12 18 :=
  Rows.join MidD273P43 MidD273P44

lemma MidD273P46 : Rows midTest 273 1073741824 1 1 8 18 :=
  Rows.join MidD273P42 MidD273P45

lemma MidD273P47 : Rows midTest 273 1073741824 1 1 1 18 :=
  Rows.join MidD273P39 MidD273P46

lemma MidD273P48 : Rows midTest 273 1073741824 1 1 18 22 :=
  Rows.join MidD273P18 MidD273P19

lemma MidD273P49 : Rows midTest 273 1073741824 1 1 22 25 :=
  Rows.join MidD273P20 MidD273P21

lemma MidD273P50 : Rows midTest 273 1073741824 1 1 18 25 :=
  Rows.join MidD273P48 MidD273P49

lemma MidD273P51 : Rows midTest 273 1073741824 1 1 25 31 :=
  Rows.join MidD273P22 MidD273P23

lemma MidD273P52 : Rows midTest 273 1073741824 1 1 31 37 :=
  Rows.join MidD273P24 MidD273P25

lemma MidD273P53 : Rows midTest 273 1073741824 1 1 25 37 :=
  Rows.join MidD273P51 MidD273P52

lemma MidD273P54 : Rows midTest 273 1073741824 1 1 18 37 :=
  Rows.join MidD273P50 MidD273P53

lemma MidD273P55 : Rows midTest 273 1073741824 1 1 37 44 :=
  Rows.join MidD273P26 MidD273P27

lemma MidD273P56 : Rows midTest 273 1073741824 1 1 44 54 :=
  Rows.join MidD273P28 MidD273P29

lemma MidD273P57 : Rows midTest 273 1073741824 1 1 37 54 :=
  Rows.join MidD273P55 MidD273P56

lemma MidD273P58 : Rows midTest 273 1073741824 1 1 54 76 :=
  Rows.join MidD273P30 MidD273P31

lemma MidD273P59 : Rows midTest 273 1073741824 1 1 76 158 :=
  Rows.join MidD273P32 MidD273P33

lemma MidD273P60 : Rows midTest 273 1073741824 1 1 54 158 :=
  Rows.join MidD273P58 MidD273P59

lemma MidD273P61 : Rows midTest 273 1073741824 1 1 37 158 :=
  Rows.join MidD273P57 MidD273P60

lemma MidD273P62 : Rows midTest 273 1073741824 1 1 18 158 :=
  Rows.join MidD273P54 MidD273P61

lemma MidD273P63 : Rows midTest 273 1073741824 1 1 1 158 :=
  Rows.join MidD273P47 MidD273P62

lemma MidD273 : Sweep midTest 273 1073741824 1 1 :=
  swept MidD273P63 (by decide +kernel)

lemma MidD286P2 : Rows midTest 286 1073741824 1 1 1 2 :=
  row_ok (n:=1984) MidD286P1 (by decide +kernel)

lemma MidD286P4 : Rows midTest 286 1073741824 1 1 2 3 :=
  row_ok (n:=704) MidD286P3 (by decide +kernel)

lemma MidD286P35 : Rows midTest 286 1073741824 1 1 1 3 :=
  Rows.join MidD286P2 MidD286P4

lemma MidD286P36 : Rows midTest 286 1073741824 1 1 3 5 :=
  Rows.join MidD286P5 MidD286P6

lemma MidD286P37 : Rows midTest 286 1073741824 1 1 1 5 :=
  Rows.join MidD286P35 MidD286P36

lemma MidD286P38 : Rows midTest 286 1073741824 1 1 5 7 :=
  Rows.join MidD286P7 MidD286P8

lemma MidD286P39 : Rows midTest 286 1073741824 1 1 7 9 :=
  Rows.join MidD286P9 MidD286P10

lemma MidD286P40 : Rows midTest 286 1073741824 1 1 5 9 :=
  Rows.join MidD286P38 MidD286P39

lemma MidD286P41 : Rows midTest 286 1073741824 1 1 1 9 :=
  Rows.join MidD286P37 MidD286P40

lemma MidD286P42 : Rows midTest 286 1073741824 1 1 9 11 :=
  Rows.join MidD286P11 MidD286P12

lemma MidD286P43 : Rows midTest 286 1073741824 1 1 11 13 :=
  Rows.join MidD286P13 MidD286P14

lemma MidD286P44 : Rows midTest 286 1073741824 1 1 9 13 :=
  Rows.join MidD286P42 MidD286P43

lemma MidD286P45 : Rows midTest 286 1073741824 1 1 13 16 :=
  Rows.join MidD286P15 MidD286P16

lemma MidD286P46 : Rows midTest 286 1073741824 1 1 16 19 :=
  Rows.join MidD286P17 MidD286P18

lemma MidD286P47 : Rows midTest 286 1073741824 1 1 13 19 :=
  Rows.join MidD286P45 MidD286P46

lemma MidD286P48 : Rows midTest 286 1073741824 1 1 9 19 :=
  Rows.join MidD286P44 MidD286P47

lemma MidD286P49 : Rows midTest 286 1073741824 1 1 1 19 :=
  Rows.join MidD286P41 MidD286P48

lemma MidD286P50 : Rows midTest 286 1073741824 1 1 19 22 :=
  Rows.join MidD286P19 MidD286P20

lemma MidD286P51 : Rows midTest 286 1073741824 1 1 22 26 :=
  Rows.join MidD286P21 MidD286P22

lemma MidD286P52 : Rows midTest 286 1073741824 1 1 19 26 :=
  Rows.join MidD286P50 MidD286P51

lemma MidD286P53 : Rows midTest 286 1073741824 1 1 26 32 :=
  Rows.join MidD286P23 MidD286P24

lemma MidD286P54 : Rows midTest 286 1073741824 1 1 32 36 :=
  Rows.join MidD286P25 MidD286P26

lemma MidD286P55 : Rows midTest 286 1073741824 1 1 26 36 :=
  Rows.join MidD286P53 MidD286P54

lemma MidD286P56 : Rows midTest 286 1073741824 1 1 19 36 :=
  Rows.join MidD286P52 MidD286P55

lemma MidD286P57 : Rows midTest 286 1073741824 1 1 36 43 :=
  Rows.join MidD286P27 MidD286P28

lemma MidD286P58 : Rows midTest 286 1073741824 1 1 43 54 :=
  Rows.join MidD286P29 MidD286P30

lemma MidD286P59 : Rows midTest 286 1073741824 1 1 36 54 :=
  Rows.join MidD286P57 MidD286P58

lemma MidD286P60 : Rows midTest 286 1073741824 1 1 54 75 :=
  Rows.join MidD286P31 MidD286P32

lemma MidD286P61 : Rows midTest 286 1073741824 1 1 75 156 :=
  Rows.join MidD286P33 MidD286P34

lemma MidD286P62 : Rows midTest 286 1073741824 1 1 54 156 :=
  Rows.join MidD286P60 MidD286P61

lemma MidD286P63 : Rows midTest 286 1073741824 1 1 36 156 :=
  Rows.join MidD286P59 MidD286P62

lemma MidD286P64 : Rows midTest 286 1073741824 1 1 19 156 :=
  Rows.join MidD286P56 MidD286P63

lemma MidD286P65 : Rows midTest 286 1073741824 1 1 1 156 :=
  Rows.join MidD286P49 MidD286P64

lemma MidD286 : Sweep midTest 286 1073741824 1 1 :=
  swept MidD286P65 (by decide +kernel)

lemma MidD330P2 : Rows midTest 330 1073741824 1 1 1 2 :=
  row_ok (n:=1856) MidD330P1 (by decide +kernel)

lemma MidD330P4 : Rows midTest 330 1073741824 1 1 2 3 :=
  row_ok (n:=640) MidD330P3 (by decide +kernel)

lemma MidD330P34 : Rows midTest 330 1073741824 1 1 2 4 :=
  Rows.join MidD330P4 MidD330P5

lemma MidD330P35 : Rows midTest 330 1073741824 1 1 1 4 :=
  Rows.join MidD330P2 MidD330P34

lemma MidD330P36 : Rows midTest 330 1073741824 1 1 4 6 :=
  Rows.join MidD330P6 MidD330P7

lemma MidD330P37 : Rows midTest 330 1073741824 1 1 6 8 :=
  Rows.join MidD330P8 MidD330P9

lemma MidD330P38 : Rows midTest 330 1073741824 1 1 4 8 :=
  Rows.join MidD330P36 MidD330P37

lemma MidD330P39 : Rows midTest 330 1073741824 1 1 1 8 :=
  Rows.join MidD330P35 MidD330P38

lemma MidD330P40 : Rows midTest 330 1073741824 1 1 8 10 :=
  Rows.join MidD330P10 MidD330P11

lemma MidD330P41 : Rows midTest 330 1073741824 1 1 10 12 :=
  Rows.join MidD330P12 MidD330P13

lemma MidD330P42 : Rows midTest 330 1073741824 1 1 8 12 :=
  Rows.join MidD330P40 MidD330P41

lemma MidD330P43 : Rows midTest 330 1073741824 1 1 12 14 :=
  Rows.join MidD330P14 MidD330P15

lemma MidD330P44 : Rows midTest 330 1073741824 1 1 14 17 :=
  Rows.join MidD330P16 MidD330P17

lemma MidD330P45 : Rows midTest 330 1073741824 1 1 12 17 :=
  Rows.join MidD330P43 MidD330P44

lemma MidD330P46 : Rows midTest 330 1073741824 1 1 8 17 :=
  Rows.join MidD330P42 MidD330P45

lemma MidD330P47 : Rows midTest 330 1073741824 1 1 1 17 :=
  Rows.join MidD330P39 MidD330P46

lemma MidD330P48 : Rows midTest 330 1073741824 1 1 17 21 :=
  Rows.join MidD330P18 MidD330P19

lemma MidD330P49 : Rows midTest 330 1073741824 1 1 21 25 :=
  Rows.join MidD330P20 MidD330P21

lemma MidD330P50 : Rows midTest 330 1073741824 1 1 17 25 :=
  Rows.join MidD330P48 MidD330P49

lemma MidD330P51 : Rows midTest 330 1073741824 1 1 25 30 :=
  Rows.join MidD330P22 MidD330P23

lemma MidD330P52 : Rows midTest 330 1073741824 1 1 30 35 :=
  Rows.join MidD330P24 MidD330P25

lemma MidD330P53 : Rows midTest 330 1073741824 1 1 25 35 :=
  Rows.join MidD330P51 MidD330P52

lemma MidD330P54 : Rows midTest 330 1073741824 1 1 17 35 :=
  Rows.join MidD330P50 MidD330P53

lemma MidD330P55 : Rows midTest 330 1073741824 1 1 35 41 :=
  Rows.join MidD330P26 MidD330P27

lemma MidD330P56 : Rows midTest 330 1073741824 1 1 41 51 :=
  Rows.join MidD330P28 MidD330P29

lemma MidD330P57 : Rows midTest 330 1073741824 1 1 35 51 :=
  Rows.join MidD330P55 MidD330P56

lemma MidD330P58 : Rows midTest 330 1073741824 1 1 51 72 :=
  Rows.join MidD330P30 MidD330P31

lemma MidD330P59 : Rows midTest 330 1073741824 1 1 72 149 :=
  Rows.join MidD330P32 MidD330P33

lemma MidD330P60 : Rows midTest 330 1073741824 1 1 51 149 :=
  Rows.join MidD330P58 MidD330P59

lemma MidD330P61 : Rows midTest 330 1073741824 1 1 35 149 :=
  Rows.join MidD330P57 MidD330P60

lemma MidD330P62 : Rows midTest 330 1073741824 1 1 17 149 :=
  Rows.join MidD330P54 MidD330P61

lemma MidD330P63 : Rows midTest 330 1073741824 1 1 1 149 :=
  Rows.join MidD330P47 MidD330P62

lemma MidD330 : Sweep midTest 330 1073741824 1 1 :=
  swept MidD330P63 (by decide +kernel)

lemma MidD385P2 : Rows midTest 385 1073741824 1 1 1 2 :=
  row_ok (n:=1728) MidD385P1 (by decide +kernel)

lemma MidD385P4 : Rows midTest 385 1073741824 1 1 2 3 :=
  row_ok (n:=640) MidD385P3 (by decide +kernel)

lemma MidD385P34 : Rows midTest 385 1073741824 1 1 2 4 :=
  Rows.join MidD385P4 MidD385P5

lemma MidD385P35 : Rows midTest 385 1073741824 1 1 1 4 :=
  Rows.join MidD385P2 MidD385P34

lemma MidD385P36 : Rows midTest 385 1073741824 1 1 4 6 :=
  Rows.join MidD385P6 MidD385P7

lemma MidD385P37 : Rows midTest 385 1073741824 1 1 6 8 :=
  Rows.join MidD385P8 MidD385P9

lemma MidD385P38 : Rows midTest 385 1073741824 1 1 4 8 :=
  Rows.join MidD385P36 MidD385P37

lemma MidD385P39 : Rows midTest 385 1073741824 1 1 1 8 :=
  Rows.join MidD385P35 MidD385P38

lemma MidD385P40 : Rows midTest 385 1073741824 1 1 8 10 :=
  Rows.join MidD385P10 MidD385P11

lemma MidD385P41 : Rows midTest 385 1073741824 1 1 10 12 :=
  Rows.join MidD385P12 MidD385P13

lemma MidD385P42 : Rows midTest 385 1073741824 1 1 8 12 :=
  Rows.join MidD385P40 MidD385P41

lemma MidD385P43 : Rows midTest 385 1073741824 1 1 12 14 :=
  Rows.join MidD385P14 MidD385P15

lemma MidD385P44 : Rows midTest 385 1073741824 1 1 14 17 :=
  Rows.join MidD385P16 MidD385P17

lemma MidD385P45 : Rows midTest 385 1073741824 1 1 12 17 :=
  Rows.join MidD385P43 MidD385P44

lemma MidD385P46 : Rows midTest 385 1073741824 1 1 8 17 :=
  Rows.join MidD385P42 MidD385P45

lemma MidD385P47 : Rows midTest 385 1073741824 1 1 1 17 :=
  Rows.join MidD385P39 MidD385P46

lemma MidD385P48 : Rows midTest 385 1073741824 1 1 17 20 :=
  Rows.join MidD385P18 MidD385P19

lemma MidD385P49 : Rows midTest 385 1073741824 1 1 20 24 :=
  Rows.join MidD385P20 MidD385P21

lemma MidD385P50 : Rows midTest 385 1073741824 1 1 17 24 :=
  Rows.join MidD385P48 MidD385P49

lemma MidD385P51 : Rows midTest 385 1073741824 1 1 24 29 :=
  Rows.join MidD385P22 MidD385P23

lemma MidD385P52 : Rows midTest 385 1073741824 1 1 29 33 :=
  Rows.join MidD385P24 MidD385P25

lemma MidD385P53 : Rows midTest 385 1073741824 1 1 24 33 :=
  Rows.join MidD385P51 MidD385P52

lemma MidD385P54 : Rows midTest 385 1073741824 1 1 17 33 :=
  Rows.join MidD385P50 MidD385P53

lemma MidD385P55 : Rows midTest 385 1073741824 1 1 33 39 :=
  Rows.join MidD385P26 MidD385P27

lemma MidD385P56 : Rows midTest 385 1073741824 1 1 39 49 :=
  Rows.join MidD385P28 MidD385P29

lemma MidD385P57 : Rows midTest 385 1073741824 1 1 33 49 :=
  Rows.join MidD385P55 MidD385P56

lemma MidD385P58 : Rows midTest 385 1073741824 1 1 49 68 :=
  Rows.join MidD385P30 MidD385P31

lemma MidD385P59 : Rows midTest 385 1073741824 1 1 68 141 :=
  Rows.join MidD385P32 MidD385P33

lemma MidD385P60 : Rows midTest 385 1073741824 1 1 49 141 :=
  Rows.join MidD385P58 MidD385P59

lemma MidD385P61 : Rows midTest 385 1073741824 1 1 33 141 :=
  Rows.join MidD385P57 MidD385P60

lemma MidD385P62 : Rows midTest 385 1073741824 1 1 17 141 :=
  Rows.join MidD385P54 MidD385P61

lemma MidD385P63 : Rows midTest 385 1073741824 1 1 1 141 :=
  Rows.join MidD385P47 MidD385P62

lemma MidD385 : Sweep midTest 385 1073741824 1 1 :=
  swept MidD385P63 (by decide +kernel)

lemma MidD390P2 : Rows midTest 390 1073741824 1 1 1 2 :=
  row_ok (n:=1664) MidD390P1 (by decide +kernel)

lemma MidD390P4 : Rows midTest 390 1073741824 1 1 2 3 :=
  row_ok (n:=640) MidD390P3 (by decide +kernel)

lemma MidD390P34 : Rows midTest 390 1073741824 1 1 2 4 :=
  Rows.join MidD390P4 MidD390P5

lemma MidD390P35 : Rows midTest 390 1073741824 1 1 1 4 :=
  Rows.join MidD390P2 MidD390P34

lemma MidD390P36 : Rows midTest 390 1073741824 1 1 4 6 :=
  Rows.join MidD390P6 MidD390P7

lemma MidD390P37 : Rows midTest 390 1073741824 1 1 6 8 :=
  Rows.join MidD390P8 MidD390P9

lemma MidD390P38 : Rows midTest 390 1073741824 1 1 4 8 :=
  Rows.join MidD390P36 MidD390P37

lemma MidD390P39 : Rows midTest 390 1073741824 1 1 1 8 :=
  Rows.join MidD390P35 MidD390P38

lemma MidD390P40 : Rows midTest 390 1073741824 1 1 8 10 :=
  Rows.join MidD390P10 MidD390P11

lemma MidD390P41 : Rows midTest 390 1073741824 1 1 10 12 :=
  Rows.join MidD390P12 MidD390P13

lemma MidD390P42 : Rows midTest 390 1073741824 1 1 8 12 :=
  Rows.join MidD390P40 MidD390P41

lemma MidD390P43 : Rows midTest 390 1073741824 1 1 12 14 :=
  Rows.join MidD390P14 MidD390P15

lemma MidD390P44 : Rows midTest 390 1073741824 1 1 14 16 :=
  Rows.join MidD390P16 MidD390P17

lemma MidD390P45 : Rows midTest 390 1073741824 1 1 12 16 :=
  Rows.join MidD390P43 MidD390P44

lemma MidD390P46 : Rows midTest 390 1073741824 1 1 8 16 :=
  Rows.join MidD390P42 MidD390P45

lemma MidD390P47 : Rows midTest 390 1073741824 1 1 1 16 :=
  Rows.join MidD390P39 MidD390P46

lemma MidD390P48 : Rows midTest 390 1073741824 1 1 16 20 :=
  Rows.join MidD390P18 MidD390P19

lemma MidD390P49 : Rows midTest 390 1073741824 1 1 20 24 :=
  Rows.join MidD390P20 MidD390P21

lemma MidD390P50 : Rows midTest 390 1073741824 1 1 16 24 :=
  Rows.join MidD390P48 MidD390P49

lemma MidD390P51 : Rows midTest 390 1073741824 1 1 24 29 :=
  Rows.join MidD390P22 MidD390P23

lemma MidD390P52 : Rows midTest 390 1073741824 1 1 29 33 :=
  Rows.join MidD390P24 MidD390P25

lemma MidD390P53 : Rows midTest 390 1073741824 1 1 24 33 :=
  Rows.join MidD390P51 MidD390P52

lemma MidD390P54 : Rows midTest 390 1073741824 1 1 16 33 :=
  Rows.join MidD390P50 MidD390P53

lemma MidD390P55 : Rows midTest 390 1073741824 1 1 33 39 :=
  Rows.join MidD390P26 MidD390P27

lemma MidD390P56 : Rows midTest 390 1073741824 1 1 39 48 :=
  Rows.join MidD390P28 MidD390P29

lemma MidD390P57 : Rows midTest 390 1073741824 1 1 33 48 :=
  Rows.join MidD390P55 MidD390P56

lemma MidD390P58 : Rows midTest 390 1073741824 1 1 48 68 :=
  Rows.join MidD390P30 MidD390P31

lemma MidD390P59 : Rows midTest 390 1073741824 1 1 68 141 :=
  Rows.join MidD390P32 MidD390P33

lemma MidD390P60 : Rows midTest 390 1073741824 1 1 48 141 :=
  Rows.join MidD390P58 MidD390P59

lemma MidD390P61 : Rows midTest 390 1073741824 1 1 33 141 :=
  Rows.join MidD390P57 MidD390P60

lemma MidD390P62 : Rows midTest 390 1073741824 1 1 16 141 :=
  Rows.join MidD390P54 MidD390P61

lemma MidD390P63 : Rows midTest 390 1073741824 1 1 1 141 :=
  Rows.join MidD390P47 MidD390P62

lemma MidD390 : Sweep midTest 390 1073741824 1 1 :=
  swept MidD390P63 (by decide +kernel)

lemma MidD429P2 : Rows midTest 429 1073741824 1 1 1 2 :=
  row_ok (n:=1600) MidD429P1 (by decide +kernel)

lemma MidD429P4 : Rows midTest 429 1073741824 1 1 2 3 :=
  row_ok (n:=576) MidD429P3 (by decide +kernel)

lemma MidD429P32 : Rows midTest 429 1073741824 1 1 2 4 :=
  Rows.join MidD429P4 MidD429P5

lemma MidD429P33 : Rows midTest 429 1073741824 1 1 1 4 :=
  Rows.join MidD429P2 MidD429P32

lemma MidD429P34 : Rows midTest 429 1073741824 1 1 4 6 :=
  Rows.join MidD429P6 MidD429P7

lemma MidD429P35 : Rows midTest 429 1073741824 1 1 6 8 :=
  Rows.join MidD429P8 MidD429P9

lemma MidD429P36 : Rows midTest 429 1073741824 1 1 4 8 :=
  Rows.join MidD429P34 MidD429P35

lemma MidD429P37 : Rows midTest 429 1073741824 1 1 1 8 :=
  Rows.join MidD429P33 MidD429P36

lemma MidD429P38 : Rows midTest 429 1073741824 1 1 9 11 :=
  Rows.join MidD429P11 MidD429P12

lemma MidD429P39 : Rows midTest 429 1073741824 1 1 8 11 :=
  Rows.join MidD429P10 MidD429P38

lemma MidD429P40 : Rows midTest 429 1073741824 1 1 11 13 :=
  Rows.join MidD429P13 MidD429P14

lemma MidD429P41 : Rows midTest 429 1073741824 1 1 13 16 :=
  Rows.join MidD429P15 MidD429P16

lemma MidD429P42 : Rows midTest 429 1073741824 1 1 11 16 :=
  Rows.join MidD429P40 MidD429P41

lemma MidD429P43 : Rows midTest 429 1073741824 1 1 8 16 :=
  Rows.join MidD429P39 MidD429P42

lemma MidD429P44 : Rows midTest 429 1073741824 1 1 1 16 :=
  Rows.join MidD429P37 MidD429P43

lemma MidD429P45 : Rows midTest 429 1073741824 1 1 18 22 :=
  Rows.join MidD429P18 MidD429P19

lemma MidD429P46 : Rows midTest 429 1073741824 1 1 16 22 :=
  Rows.join MidD429P17 MidD429P45

lemma MidD429P47 : Rows midTest 429 1073741824 1 1 22 26 :=
  Rows.join MidD429P20 MidD429P21

lemma MidD429P48 : Rows midTest 429 1073741824 1 1 26 32 :=
  Rows.join MidD429P22 MidD429P23

lemma MidD429P49 : Rows midTest 429 1073741824 1 1 22 32 :=
  Rows.join MidD429P47 MidD429P48

lemma MidD429P50 : Rows midTest 429 1073741824 1 1 16 32 :=
  Rows.join MidD429P46 MidD429P49

lemma MidD429P51 : Rows midTest 429 1073741824 1 1 32 38 :=
  Rows.join MidD429P24 MidD429P25

lemma MidD429P52 : Rows midTest 429 1073741824 1 1 38 47 :=
  Rows.join MidD429P26 MidD429P27

lemma MidD429P53 : Rows midTest 429 1073741824 1 1 32 47 :=
  Rows.join MidD429P51 MidD429P52

lemma MidD429P54 : Rows midTest 429 1073741824 1 1 47 66 :=
  Rows.join MidD429P28 MidD429P29

lemma MidD429P55 : Rows midTest 429 1073741824 1 1 66 136 :=
  Rows.join MidD429P30 MidD429P31

lemma MidD429P56 : Rows midTest 429 1073741824 1 1 47 136 :=
  Rows.join MidD429P54 MidD429P55

lemma MidD429P57 : Rows midTest 429 1073741824 1 1 32 136 :=
  Rows.join MidD429P53 MidD429P56

lemma MidD429P58 : Rows midTest 429 1073741824 1 1 16 136 :=
  Rows.join MidD429P50 MidD429P57

lemma MidD429P59 : Rows midTest 429 1073741824 1 1 1 136 :=
  Rows.join MidD429P44 MidD429P58

lemma MidD429 : Sweep midTest 429 1073741824 1 1 :=
  swept MidD429P59 (by decide +kernel)

lemma MidD455P2 : Rows midTest 455 1073741824 1 1 1 2 :=
  row_ok (n:=1536) MidD455P1 (by decide +kernel)

lemma MidD455P4 : Rows midTest 455 1073741824 1 1 2 3 :=
  row_ok (n:=576) MidD455P3 (by decide +kernel)

lemma MidD455P32 : Rows midTest 455 1073741824 1 1 2 4 :=
  Rows.join MidD455P4 MidD455P5

lemma MidD455P33 : Rows midTest 455 1073741824 1 1 1 4 :=
  Rows.join MidD455P2 MidD455P32

lemma MidD455P34 : Rows midTest 455 1073741824 1 1 4 6 :=
  Rows.join MidD455P6 MidD455P7

lemma MidD455P35 : Rows midTest 455 1073741824 1 1 6 8 :=
  Rows.join MidD455P8 MidD455P9

lemma MidD455P36 : Rows midTest 455 1073741824 1 1 4 8 :=
  Rows.join MidD455P34 MidD455P35

lemma MidD455P37 : Rows midTest 455 1073741824 1 1 1 8 :=
  Rows.join MidD455P33 MidD455P36

lemma MidD455P38 : Rows midTest 455 1073741824 1 1 9 11 :=
  Rows.join MidD455P11 MidD455P12

lemma MidD455P39 : Rows midTest 455 1073741824 1 1 8 11 :=
  Rows.join MidD455P10 MidD455P38

lemma MidD455P40 : Rows midTest 455 1073741824 1 1 11 13 :=
  Rows.join MidD455P13 MidD455P14

lemma MidD455P41 : Rows midTest 455 1073741824 1 1 13 15 :=
  Rows.join MidD455P15 MidD455P16

lemma MidD455P42 : Rows midTest 455 1073741824 1 1 11 15 :=
  Rows.join MidD455P40 MidD455P41

lemma MidD455P43 : Rows midTest 455 1073741824 1 1 8 15 :=
  Rows.join MidD455P39 MidD455P42

lemma MidD455P44 : Rows midTest 455 1073741824 1 1 1 15 :=
  Rows.join MidD455P37 MidD455P43

lemma MidD455P45 : Rows midTest 455 1073741824 1 1 17 21 :=
  Rows.join MidD455P18 MidD455P19

lemma MidD455P46 : Rows midTest 455 1073741824 1 1 15 21 :=
  Rows.join MidD455P17 MidD455P45

lemma MidD455P47 : Rows midTest 455 1073741824 1 1 21 26 :=
  Rows.join MidD455P20 MidD455P21

lemma MidD455P48 : Rows midTest 455 1073741824 1 1 26 31 :=
  Rows.join MidD455P22 MidD455P23

lemma MidD455P49 : Rows midTest 455 1073741824 1 1 21 31 :=
  Rows.join MidD455P47 MidD455P48

lemma MidD455P50 : Rows midTest 455 1073741824 1 1 15 31 :=
  Rows.join MidD455P46 MidD455P49

lemma MidD455P51 : Rows midTest 455 1073741824 1 1 31 37 :=
  Rows.join MidD455P24 MidD455P25

lemma MidD455P52 : Rows midTest 455 1073741824 1 1 37 46 :=
  Rows.join MidD455P26 MidD455P27

lemma MidD455P53 : Rows midTest 455 1073741824 1 1 31 46 :=
  Rows.join MidD455P51 MidD455P52

lemma MidD455P54 : Rows midTest 455 1073741824 1 1 46 65 :=
  Rows.join MidD455P28 MidD455P29

lemma MidD455P55 : Rows midTest 455 1073741824 1 1 65 134 :=
  Rows.join MidD455P30 MidD455P31

lemma MidD455P56 : Rows midTest 455 1073741824 1 1 46 134 :=
  Rows.join MidD455P54 MidD455P55

lemma MidD455P57 : Rows midTest 455 1073741824 1 1 31 134 :=
  Rows.join MidD455P53 MidD455P56

lemma MidD455P58 : Rows midTest 455 1073741824 1 1 15 134 :=
  Rows.join MidD455P50 MidD455P57

lemma MidD455P59 : Rows midTest 455 1073741824 1 1 1 134 :=
  Rows.join MidD455P44 MidD455P58

lemma MidD455 : Sweep midTest 455 1073741824 1 1 :=
  swept MidD455P59 (by decide +kernel)

lemma MidD462P2 : Rows midTest 462 1073741824 1 1 1 2 :=
  row_ok (n:=1536) MidD462P1 (by decide +kernel)

lemma MidD462P4 : Rows midTest 462 1073741824 1 1 2 3 :=
  row_ok (n:=576) MidD462P3 (by decide +kernel)

lemma MidD462P33 : Rows midTest 462 1073741824 1 1 2 4 :=
  Rows.join MidD462P4 MidD462P5

lemma MidD462P34 : Rows midTest 462 1073741824 1 1 1 4 :=
  Rows.join MidD462P2 MidD462P33

lemma MidD462P35 : Rows midTest 462 1073741824 1 1 4 6 :=
  Rows.join MidD462P6 MidD462P7

lemma MidD462P36 : Rows midTest 462 1073741824 1 1 6 8 :=
  Rows.join MidD462P8 MidD462P9

lemma MidD462P37 : Rows midTest 462 1073741824 1 1 4 8 :=
  Rows.join MidD462P35 MidD462P36

lemma MidD462P38 : Rows midTest 462 1073741824 1 1 1 8 :=
  Rows.join MidD462P34 MidD462P37

lemma MidD462P39 : Rows midTest 462 1073741824 1 1 8 10 :=
  Rows.join MidD462P10 MidD462P11

lemma MidD462P40 : Rows midTest 462 1073741824 1 1 10 12 :=
  Rows.join MidD462P12 MidD462P13

lemma MidD462P41 : Rows midTest 462 1073741824 1 1 8 12 :=
  Rows.join MidD462P39 MidD462P40

lemma MidD462P42 : Rows midTest 462 1073741824 1 1 12 14 :=
  Rows.join MidD462P14 MidD462P15

lemma MidD462P43 : Rows midTest 462 1073741824 1 1 14 16 :=
  Rows.join MidD462P16 MidD462P17

lemma MidD462P44 : Rows midTest 462 1073741824 1 1 12 16 :=
  Rows.join MidD462P42 MidD462P43

lemma MidD462P45 : Rows midTest 462 1073741824 1 1 8 16 :=
  Rows.join MidD462P41 MidD462P44

lemma MidD462P46 : Rows midTest 462 1073741824 1 1 1 16 :=
  Rows.join MidD462P38 MidD462P45

lemma MidD462P47 : Rows midTest 462 1073741824 1 1 18 21 :=
  Rows.join MidD462P19 MidD462P20

lemma MidD462P48 : Rows midTest 462 1073741824 1 1 16 21 :=
  Rows.join MidD462P18 MidD462P47

lemma MidD462P49 : Rows midTest 462 1073741824 1 1 21 26 :=
  Rows.join MidD462P21 MidD462P22

lemma MidD462P50 : Rows midTest 462 1073741824 1 1 26 31 :=
  Rows.join MidD462P23 MidD462P24

lemma MidD462P51 : Rows midTest 462 1073741824 1 1 21 31 :=
  Rows.join MidD462P49 MidD462P50

lemma MidD462P52 : Rows midTest 462 1073741824 1 1 16 31 :=
  Rows.join MidD462P48 MidD462P51

lemma MidD462P53 : Rows midTest 462 1073741824 1 1 31 37 :=
  Rows.join MidD462P25 MidD462P26

lemma MidD462P54 : Rows midTest 462 1073741824 1 1 37 46 :=
  Rows.join MidD462P27 MidD462P28

lemma MidD462P55 : Rows midTest 462 1073741824 1 1 31 46 :=
  Rows.join MidD462P53 MidD462P54

lemma MidD462P56 : Rows midTest 462 1073741824 1 1 46 64 :=
  Rows.join MidD462P29 MidD462P30

lemma MidD462P57 : Rows midTest 462 1073741824 1 1 64 133 :=
  Rows.join MidD462P31 MidD462P32

lemma MidD462P58 : Rows midTest 462 1073741824 1 1 46 133 :=
  Rows.join MidD462P56 MidD462P57

lemma MidD462P59 : Rows midTest 462 1073741824 1 1 31 133 :=
  Rows.join MidD462P55 MidD462P58

lemma MidD462P60 : Rows midTest 462 1073741824 1 1 16 133 :=
  Rows.join MidD462P52 MidD462P59

lemma MidD462P61 : Rows midTest 462 1073741824 1 1 1 133 :=
  Rows.join MidD462P46 MidD462P60

lemma MidD462 : Sweep midTest 462 1073741824 1 1 :=
  swept MidD462P61 (by decide +kernel)

lemma MidD546P2 : Rows midTest 546 1073741824 1 1 1 2 :=
  row_ok (n:=1408) MidD546P1 (by decide +kernel)

lemma MidD546P31 : Rows midTest 546 1073741824 1 1 2 4 :=
  Rows.join MidD546P3 MidD546P4

lemma MidD546P32 : Rows midTest 546 1073741824 1 1 1 4 :=
  Rows.join MidD546P2 MidD546P31

lemma MidD546P33 : Rows midTest 546 1073741824 1 1 4 6 :=
  Rows.join MidD546P5 MidD546P6

lemma MidD546P34 : Rows midTest 546 1073741824 1 1 6 8 :=
  Rows.join MidD546P7 MidD546P8

lemma MidD546P35 : Rows midTest 546 1073741824 1 1 4 8 :=
  Rows.join MidD546P33 MidD546P34

lemma MidD546P36 : Rows midTest 546 1073741824 1 1 1 8 :=
  Rows.join MidD546P32 MidD546P35

lemma MidD546P37 : Rows midTest 546 1073741824 1 1 9 11 :=
  Rows.join MidD546P10 MidD546P11

lemma MidD546P38 : Rows midTest 546 1073741824 1 1 8 11 :=
  Rows.join MidD546P9 MidD546P37

lemma MidD546P39 : Rows midTest 546 1073741824 1 1 11 13 :=
  Rows.join MidD546P12 MidD546P13

lemma MidD546P40 : Rows midTest 546 1073741824 1 1 13 16 :=
  Rows.join MidD546P14 MidD546P15

lemma MidD546P41 : Rows midTest 546 1073741824 1 1 11 16 :=
  Rows.join MidD546P39 MidD546P40

lemma MidD546P42 : Rows midTest 546 1073741824 1 1 8 16 :=
  Rows.join MidD546P38 MidD546P41

lemma MidD546P43 : Rows midTest 546 1073741824 1 1 1 16 :=
  Rows.join MidD546P36 MidD546P42

lemma MidD546P44 : Rows midTest 546 1073741824 1 1 18 21 :=
  Rows.join MidD546P17 MidD546P18

lemma MidD546P45 : Rows midTest 546 1073741824 1 1 16 21 :=
  Rows.join MidD546P16 MidD546P44

lemma MidD546P46 : Rows midTest 546 1073741824 1 1 21 26 :=
  Rows.join MidD546P19 MidD546P20

lemma MidD546P47 : Rows midTest 546 1073741824 1 1 26 29 :=
  Rows.join MidD546P21 MidD546P22

lemma MidD546P48 : Rows midTest 546 1073741824 1 1 21 29 :=
  Rows.join MidD546P46 MidD546P47

lemma MidD546P49 : Rows midTest 546 1073741824 1 1 16 29 :=
  Rows.join MidD546P45 MidD546P48

lemma MidD546P50 : Rows midTest 546 1073741824 1 1 29 35 :=
  Rows.join MidD546P23 MidD546P24

lemma MidD546P51 : Rows midTest 546 1073741824 1 1 35 43 :=
  Rows.join MidD546P25 MidD546P26

lemma MidD546P52 : Rows midTest 546 1073741824 1 1 29 43 :=
  Rows.join MidD546P50 MidD546P51

lemma MidD546P53 : Rows midTest 546 1073741824 1 1 43 61 :=
  Rows.join MidD546P27 MidD546P28

lemma MidD546P54 : Rows midTest 546 1073741824 1 1 61 126 :=
  Rows.join MidD546P29 MidD546P30

lemma MidD546P55 : Rows midTest 546 1073741824 1 1 43 126 :=
  Rows.join MidD546P53 MidD546P54

lemma MidD546P56 : Rows midTest 546 1073741824 1 1 29 126 :=
  Rows.join MidD546P52 MidD546P55

lemma MidD546P57 : Rows midTest 546 1073741824 1 1 16 126 :=
  Rows.join MidD546P49 MidD546P56

lemma MidD546P58 : Rows midTest 546 1073741824 1 1 1 126 :=
  Rows.join MidD546P43 MidD546P57

lemma MidD546 : Sweep midTest 546 1073741824 1 1 :=
  swept MidD546P58 (by decide +kernel)

lemma MidD715P2 : Rows midTest 715 1073741824 1 1 1 2 :=
  row_ok (n:=1280) MidD715P1 (by decide +kernel)

lemma MidD715P30 : Rows midTest 715 1073741824 1 1 2 4 :=
  Rows.join MidD715P3 MidD715P4

lemma MidD715P31 : Rows midTest 715 1073741824 1 1 1 4 :=
  Rows.join MidD715P2 MidD715P30

lemma MidD715P32 : Rows midTest 715 1073741824 1 1 4 6 :=
  Rows.join MidD715P5 MidD715P6

lemma MidD715P33 : Rows midTest 715 1073741824 1 1 6 8 :=
  Rows.join MidD715P7 MidD715P8

lemma MidD715P34 : Rows midTest 715 1073741824 1 1 4 8 :=
  Rows.join MidD715P32 MidD715P33

lemma MidD715P35 : Rows midTest 715 1073741824 1 1 1 8 :=
  Rows.join MidD715P31 MidD715P34

lemma MidD715P36 : Rows midTest 715 1073741824 1 1 9 11 :=
  Rows.join MidD715P10 MidD715P11

lemma MidD715P37 : Rows midTest 715 1073741824 1 1 8 11 :=
  Rows.join MidD715P9 MidD715P36

lemma MidD715P38 : Rows midTest 715 1073741824 1 1 11 13 :=
  Rows.join MidD715P12 MidD715P13

lemma MidD715P39 : Rows midTest 715 1073741824 1 1 13 16 :=
  Rows.join MidD715P14 MidD715P15

lemma MidD715P40 : Rows midTest 715 1073741824 1 1 11 16 :=
  Rows.join MidD715P38 MidD715P39

lemma MidD715P41 : Rows midTest 715 1073741824 1 1 8 16 :=
  Rows.join MidD715P37 MidD715P40

lemma MidD715P42 : Rows midTest 715 1073741824 1 1 1 16 :=
  Rows.join MidD715P35 MidD715P41

lemma MidD715P43 : Rows midTest 715 1073741824 1 1 17 21 :=
  Rows.join MidD715P17 MidD715P18

lemma MidD715P44 : Rows midTest 715 1073741824 1 1 16 21 :=
  Rows.join MidD715P16 MidD715P43

lemma MidD715P45 : Rows midTest 715 1073741824 1 1 21 25 :=
  Rows.join MidD715P19 MidD715P20

lemma MidD715P46 : Rows midTest 715 1073741824 1 1 25 29 :=
  Rows.join MidD715P21 MidD715P22

lemma MidD715P47 : Rows midTest 715 1073741824 1 1 21 29 :=
  Rows.join MidD715P45 MidD715P46

lemma MidD715P48 : Rows midTest 715 1073741824 1 1 16 29 :=
  Rows.join MidD715P44 MidD715P47

lemma MidD715P49 : Rows midTest 715 1073741824 1 1 32 40 :=
  Rows.join MidD715P24 MidD715P25

lemma MidD715P50 : Rows midTest 715 1073741824 1 1 29 40 :=
  Rows.join MidD715P23 MidD715P49

lemma MidD715P51 : Rows midTest 715 1073741824 1 1 40 56 :=
  Rows.join MidD715P26 MidD715P27

lemma MidD715P52 : Rows midTest 715 1073741824 1 1 56 115 :=
  Rows.join MidD715P28 MidD715P29

lemma MidD715P53 : Rows midTest 715 1073741824 1 1 40 115 :=
  Rows.join MidD715P51 MidD715P52

lemma MidD715P54 : Rows midTest 715 1073741824 1 1 29 115 :=
  Rows.join MidD715P50 MidD715P53

lemma MidD715P55 : Rows midTest 715 1073741824 1 1 16 115 :=
  Rows.join MidD715P48 MidD715P54

lemma MidD715P56 : Rows midTest 715 1073741824 1 1 1 115 :=
  Rows.join MidD715P42 MidD715P55

lemma MidD715 : Sweep midTest 715 1073741824 1 1 :=
  swept MidD715P56 (by decide +kernel)

lemma MidD770P2 : Rows midTest 770 1073741824 1 1 1 2 :=
  row_ok (n:=1216) MidD770P1 (by decide +kernel)

lemma MidD770P30 : Rows midTest 770 1073741824 1 1 2 4 :=
  Rows.join MidD770P3 MidD770P4

lemma MidD770P31 : Rows midTest 770 1073741824 1 1 1 4 :=
  Rows.join MidD770P2 MidD770P30

lemma MidD770P32 : Rows midTest 770 1073741824 1 1 4 6 :=
  Rows.join MidD770P5 MidD770P6

lemma MidD770P33 : Rows midTest 770 1073741824 1 1 6 8 :=
  Rows.join MidD770P7 MidD770P8

lemma MidD770P34 : Rows midTest 770 1073741824 1 1 4 8 :=
  Rows.join MidD770P32 MidD770P33

lemma MidD770P35 : Rows midTest 770 1073741824 1 1 1 8 :=
  Rows.join MidD770P31 MidD770P34

lemma MidD770P36 : Rows midTest 770 1073741824 1 1 9 11 :=
  Rows.join MidD770P10 MidD770P11

lemma MidD770P37 : Rows midTest 770 1073741824 1 1 8 11 :=
  Rows.join MidD770P9 MidD770P36

lemma MidD770P38 : Rows midTest 770 1073741824 1 1 11 13 :=
  Rows.join MidD770P12 MidD770P13

lemma MidD770P39 : Rows midTest 770 1073741824 1 1 13 16 :=
  Rows.join MidD770P14 MidD770P15

lemma MidD770P40 : Rows midTest 770 1073741824 1 1 11 16 :=
  Rows.join MidD770P38 MidD770P39

lemma MidD770P41 : Rows midTest 770 1073741824 1 1 8 16 :=
  Rows.join MidD770P37 MidD770P40

lemma MidD770P42 : Rows midTest 770 1073741824 1 1 1 16 :=
  Rows.join MidD770P35 MidD770P41

lemma MidD770P43 : Rows midTest 770 1073741824 1 1 17 21 :=
  Rows.join MidD770P17 MidD770P18

lemma MidD770P44 : Rows midTest 770 1073741824 1 1 16 21 :=
  Rows.join MidD770P16 MidD770P43

lemma MidD770P45 : Rows midTest 770 1073741824 1 1 21 25 :=
  Rows.join MidD770P19 MidD770P20

lemma MidD770P46 : Rows midTest 770 1073741824 1 1 25 28 :=
  Rows.join MidD770P21 MidD770P22

lemma MidD770P47 : Rows midTest 770 1073741824 1 1 21 28 :=
  Rows.join MidD770P45 MidD770P46

lemma MidD770P48 : Rows midTest 770 1073741824 1 1 16 28 :=
  Rows.join MidD770P44 MidD770P47

lemma MidD770P49 : Rows midTest 770 1073741824 1 1 31 39 :=
  Rows.join MidD770P24 MidD770P25

lemma MidD770P50 : Rows midTest 770 1073741824 1 1 28 39 :=
  Rows.join MidD770P23 MidD770P49

lemma MidD770P51 : Rows midTest 770 1073741824 1 1 39 54 :=
  Rows.join MidD770P26 MidD770P27

lemma MidD770P52 : Rows midTest 770 1073741824 1 1 54 112 :=
  Rows.join MidD770P28 MidD770P29

lemma MidD770P53 : Rows midTest 770 1073741824 1 1 39 112 :=
  Rows.join MidD770P51 MidD770P52

lemma MidD770P54 : Rows midTest 770 1073741824 1 1 28 112 :=
  Rows.join MidD770P50 MidD770P53

lemma MidD770P55 : Rows midTest 770 1073741824 1 1 16 112 :=
  Rows.join MidD770P48 MidD770P54

lemma MidD770P56 : Rows midTest 770 1073741824 1 1 1 112 :=
  Rows.join MidD770P42 MidD770P55

lemma MidD770 : Sweep midTest 770 1073741824 1 1 :=
  swept MidD770P56 (by decide +kernel)

lemma MidD858P2 : Rows midTest 858 1073741824 1 1 1 2 :=
  row_ok (n:=1152) MidD858P1 (by decide +kernel)

lemma MidD858P29 : Rows midTest 858 1073741824 1 1 2 4 :=
  Rows.join MidD858P3 MidD858P4

lemma MidD858P30 : Rows midTest 858 1073741824 1 1 1 4 :=
  Rows.join MidD858P2 MidD858P29

lemma MidD858P31 : Rows midTest 858 1073741824 1 1 5 7 :=
  Rows.join MidD858P6 MidD858P7

lemma MidD858P32 : Rows midTest 858 1073741824 1 1 4 7 :=
  Rows.join MidD858P5 MidD858P31

lemma MidD858P33 : Rows midTest 858 1073741824 1 1 1 7 :=
  Rows.join MidD858P30 MidD858P32

lemma MidD858P34 : Rows midTest 858 1073741824 1 1 8 10 :=
  Rows.join MidD858P9 MidD858P10

lemma MidD858P35 : Rows midTest 858 1073741824 1 1 7 10 :=
  Rows.join MidD858P8 MidD858P34

lemma MidD858P36 : Rows midTest 858 1073741824 1 1 10 12 :=
  Rows.join MidD858P11 MidD858P12

lemma MidD858P37 : Rows midTest 858 1073741824 1 1 12 15 :=
  Rows.join MidD858P13 MidD858P14

lemma MidD858P38 : Rows midTest 858 1073741824 1 1 10 15 :=
  Rows.join MidD858P36 MidD858P37

lemma MidD858P39 : Rows midTest 858 1073741824 1 1 7 15 :=
  Rows.join MidD858P35 MidD858P38

lemma MidD858P40 : Rows midTest 858 1073741824 1 1 1 15 :=
  Rows.join MidD858P33 MidD858P39

lemma MidD858P41 : Rows midTest 858 1073741824 1 1 16 19 :=
  Rows.join MidD858P16 MidD858P17

lemma MidD858P42 : Rows midTest 858 1073741824 1 1 15 19 :=
  Rows.join MidD858P15 MidD858P41

lemma MidD858P43 : Rows midTest 858 1073741824 1 1 19 24 :=
  Rows.join MidD858P18 MidD858P19

lemma MidD858P44 : Rows midTest 858 1073741824 1 1 24 27 :=
  Rows.join MidD858P20 MidD858P21

lemma MidD858P45 : Rows midTest 858 1073741824 1 1 19 27 :=
  Rows.join MidD858P43 MidD858P44

lemma MidD858P46 : Rows midTest 858 1073741824 1 1 15 27 :=
  Rows.join MidD858P42 MidD858P45

lemma MidD858P47 : Rows midTest 858 1073741824 1 1 30 37 :=
  Rows.join MidD858P23 MidD858P24

lemma MidD858P48 : Rows midTest 858 1073741824 1 1 27 37 :=
  Rows.join MidD858P22 MidD858P47

lemma MidD858P49 : Rows midTest 858 1073741824 1 1 37 52 :=
  Rows.join MidD858P25 MidD858P26

lemma MidD858P50 : Rows midTest 858 1073741824 1 1 52 108 :=
  Rows.join MidD858P27 MidD858P28

lemma MidD858P51 : Rows midTest 858 1073741824 1 1 37 108 :=
  Rows.join MidD858P49 MidD858P50

lemma MidD858P52 : Rows midTest 858 1073741824 1 1 27 108 :=
  Rows.join MidD858P48 MidD858P51

lemma MidD858P53 : Rows midTest 858 1073741824 1 1 15 108 :=
  Rows.join MidD858P46 MidD858P52

lemma MidD858P54 : Rows midTest 858 1073741824 1 1 1 108 :=
  Rows.join MidD858P40 MidD858P53

lemma MidD858 : Sweep midTest 858 1073741824 1 1 :=
  swept MidD858P54 (by decide +kernel)

lemma MidD910P2 : Rows midTest 910 1073741824 1 1 1 2 :=
  row_ok (n:=1088) MidD910P1 (by decide +kernel)

lemma MidD910P30 : Rows midTest 910 1073741824 1 1 2 4 :=
  Rows.join MidD910P3 MidD910P4

lemma MidD910P31 : Rows midTest 910 1073741824 1 1 1 4 :=
  Rows.join MidD910P2 MidD910P30

lemma MidD910P32 : Rows midTest 910 1073741824 1 1 4 6 :=
  Rows.join MidD910P5 MidD910P6

lemma MidD910P33 : Rows midTest 910 1073741824 1 1 6 8 :=
  Rows.join MidD910P7 MidD910P8

lemma MidD910P34 : Rows midTest 910 1073741824 1 1 4 8 :=
  Rows.join MidD910P32 MidD910P33

lemma MidD910P35 : Rows midTest 910 1073741824 1 1 1 8 :=
  Rows.join MidD910P31 MidD910P34

lemma MidD910P36 : Rows midTest 910 1073741824 1 1 9 11 :=
  Rows.join MidD910P10 MidD910P11

lemma MidD910P37 : Rows midTest 910 1073741824 1 1 8 11 :=
  Rows.join MidD910P9 MidD910P36

lemma MidD910P38 : Rows midTest 910 1073741824 1 1 11 13 :=
  Rows.join MidD910P12 MidD910P13

lemma MidD910P39 : Rows midTest 910 1073741824 1 1 13 15 :=
  Rows.join MidD910P14 MidD910P15

lemma MidD910P40 : Rows midTest 910 1073741824 1 1 11 15 :=
  Rows.join MidD910P38 MidD910P39

lemma MidD910P41 : Rows midTest 910 1073741824 1 1 8 15 :=
  Rows.join MidD910P37 MidD910P40

lemma MidD910P42 : Rows midTest 910 1073741824 1 1 1 15 :=
  Rows.join MidD910P35 MidD910P41

lemma MidD910P43 : Rows midTest 910 1073741824 1 1 16 20 :=
  Rows.join MidD910P17 MidD910P18

lemma MidD910P44 : Rows midTest 910 1073741824 1 1 15 20 :=
  Rows.join MidD910P16 MidD910P43

lemma MidD910P45 : Rows midTest 910 1073741824 1 1 20 23 :=
  Rows.join MidD910P19 MidD910P20

lemma MidD910P46 : Rows midTest 910 1073741824 1 1 23 27 :=
  Rows.join MidD910P21 MidD910P22

lemma MidD910P47 : Rows midTest 910 1073741824 1 1 20 27 :=
  Rows.join MidD910P45 MidD910P46

lemma MidD910P48 : Rows midTest 910 1073741824 1 1 15 27 :=
  Rows.join MidD910P44 MidD910P47

lemma MidD910P49 : Rows midTest 910 1073741824 1 1 29 37 :=
  Rows.join MidD910P24 MidD910P25

lemma MidD910P50 : Rows midTest 910 1073741824 1 1 27 37 :=
  Rows.join MidD910P23 MidD910P49

lemma MidD910P51 : Rows midTest 910 1073741824 1 1 37 51 :=
  Rows.join MidD910P26 MidD910P27

lemma MidD910P52 : Rows midTest 910 1073741824 1 1 51 106 :=
  Rows.join MidD910P28 MidD910P29

lemma MidD910P53 : Rows midTest 910 1073741824 1 1 37 106 :=
  Rows.join MidD910P51 MidD910P52

lemma MidD910P54 : Rows midTest 910 1073741824 1 1 27 106 :=
  Rows.join MidD910P50 MidD910P53

lemma MidD910P55 : Rows midTest 910 1073741824 1 1 15 106 :=
  Rows.join MidD910P48 MidD910P54

lemma MidD910P56 : Rows midTest 910 1073741824 1 1 1 106 :=
  Rows.join MidD910P42 MidD910P55

lemma MidD910 : Sweep midTest 910 1073741824 1 1 :=
  swept MidD910P56 (by decide +kernel)

lemma MidD1001P2 : Rows midTest 1001 1073741824 1 1 1 2 :=
  row_ok (n:=1088) MidD1001P1 (by decide +kernel)

lemma MidD1001P28 : Rows midTest 1001 1073741824 1 1 2 4 :=
  Rows.join MidD1001P3 MidD1001P4

lemma MidD1001P29 : Rows midTest 1001 1073741824 1 1 1 4 :=
  Rows.join MidD1001P2 MidD1001P28

lemma MidD1001P30 : Rows midTest 1001 1073741824 1 1 5 7 :=
  Rows.join MidD1001P6 MidD1001P7

lemma MidD1001P31 : Rows midTest 1001 1073741824 1 1 4 7 :=
  Rows.join MidD1001P5 MidD1001P30

lemma MidD1001P32 : Rows midTest 1001 1073741824 1 1 1 7 :=
  Rows.join MidD1001P29 MidD1001P31

lemma MidD1001P33 : Rows midTest 1001 1073741824 1 1 8 10 :=
  Rows.join MidD1001P9 MidD1001P10

lemma MidD1001P34 : Rows midTest 1001 1073741824 1 1 7 10 :=
  Rows.join MidD1001P8 MidD1001P33

lemma MidD1001P35 : Rows midTest 1001 1073741824 1 1 10 12 :=
  Rows.join MidD1001P11 MidD1001P12

lemma MidD1001P36 : Rows midTest 1001 1073741824 1 1 12 15 :=
  Rows.join MidD1001P13 MidD1001P14

lemma MidD1001P37 : Rows midTest 1001 1073741824 1 1 10 15 :=
  Rows.join MidD1001P35 MidD1001P36

lemma MidD1001P38 : Rows midTest 1001 1073741824 1 1 7 15 :=
  Rows.join MidD1001P34 MidD1001P37

lemma MidD1001P39 : Rows midTest 1001 1073741824 1 1 1 15 :=
  Rows.join MidD1001P32 MidD1001P38

lemma MidD1001P40 : Rows midTest 1001 1073741824 1 1 17 21 :=
  Rows.join MidD1001P16 MidD1001P17

lemma MidD1001P41 : Rows midTest 1001 1073741824 1 1 15 21 :=
  Rows.join MidD1001P15 MidD1001P40

lemma MidD1001P42 : Rows midTest 1001 1073741824 1 1 23 26 :=
  Rows.join MidD1001P19 MidD1001P20

lemma MidD1001P43 : Rows midTest 1001 1073741824 1 1 21 26 :=
  Rows.join MidD1001P18 MidD1001P42

lemma MidD1001P44 : Rows midTest 1001 1073741824 1 1 15 26 :=
  Rows.join MidD1001P41 MidD1001P43

lemma MidD1001P45 : Rows midTest 1001 1073741824 1 1 28 36 :=
  Rows.join MidD1001P22 MidD1001P23

lemma MidD1001P46 : Rows midTest 1001 1073741824 1 1 26 36 :=
  Rows.join MidD1001P21 MidD1001P45

lemma MidD1001P47 : Rows midTest 1001 1073741824 1 1 36 50 :=
  Rows.join MidD1001P24 MidD1001P25

lemma MidD1001P48 : Rows midTest 1001 1073741824 1 1 50 103 :=
  Rows.join MidD1001P26 MidD1001P27

lemma MidD1001P49 : Rows midTest 1001 1073741824 1 1 36 103 :=
  Rows.join MidD1001P47 MidD1001P48

lemma MidD1001P50 : Rows midTest 1001 1073741824 1 1 26 103 :=
  Rows.join MidD1001P46 MidD1001P49

lemma MidD1001P51 : Rows midTest 1001 1073741824 1 1 15 103 :=
  Rows.join MidD1001P44 MidD1001P50

lemma MidD1001P52 : Rows midTest 1001 1073741824 1 1 1 103 :=
  Rows.join MidD1001P39 MidD1001P51

lemma MidD1001 : Sweep midTest 1001 1073741824 1 1 :=
  swept MidD1001P52 (by decide +kernel)

lemma MidD1155P2 : Rows midTest 1155 1073741824 1 1 1 2 :=
  row_ok (n:=1024) MidD1155P1 (by decide +kernel)

lemma MidD1155P28 : Rows midTest 1155 1073741824 1 1 2 4 :=
  Rows.join MidD1155P3 MidD1155P4

lemma MidD1155P29 : Rows midTest 1155 1073741824 1 1 1 4 :=
  Rows.join MidD1155P2 MidD1155P28

lemma MidD1155P30 : Rows midTest 1155 1073741824 1 1 5 7 :=
  Rows.join MidD1155P6 MidD1155P7

lemma MidD1155P31 : Rows midTest 1155 1073741824 1 1 4 7 :=
  Rows.join MidD1155P5 MidD1155P30

lemma MidD1155P32 : Rows midTest 1155 1073741824 1 1 1 7 :=
  Rows.join MidD1155P29 MidD1155P31

lemma MidD1155P33 : Rows midTest 1155 1073741824 1 1 8 10 :=
  Rows.join MidD1155P9 MidD1155P10

lemma MidD1155P34 : Rows midTest 1155 1073741824 1 1 7 10 :=
  Rows.join MidD1155P8 MidD1155P33

lemma MidD1155P35 : Rows midTest 1155 1073741824 1 1 10 12 :=
  Rows.join MidD1155P11 MidD1155P12

lemma MidD1155P36 : Rows midTest 1155 1073741824 1 1 12 14 :=
  Rows.join MidD1155P13 MidD1155P14

lemma MidD1155P37 : Rows midTest 1155 1073741824 1 1 10 14 :=
  Rows.join MidD1155P35 MidD1155P36

lemma MidD1155P38 : Rows midTest 1155 1073741824 1 1 7 14 :=
  Rows.join MidD1155P34 MidD1155P37

lemma MidD1155P39 : Rows midTest 1155 1073741824 1 1 1 14 :=
  Rows.join MidD1155P32 MidD1155P38

lemma MidD1155P40 : Rows midTest 1155 1073741824 1 1 15 19 :=
  Rows.join MidD1155P16 MidD1155P17

lemma MidD1155P41 : Rows midTest 1155 1073741824 1 1 14 19 :=
  Rows.join MidD1155P15 MidD1155P40

lemma MidD1155P42 : Rows midTest 1155 1073741824 1 1 22 25 :=
  Rows.join MidD1155P19 MidD1155P20

lemma MidD1155P43 : Rows midTest 1155 1073741824 1 1 19 25 :=
  Rows.join MidD1155P18 MidD1155P42

lemma MidD1155P44 : Rows midTest 1155 1073741824 1 1 14 25 :=
  Rows.join MidD1155P41 MidD1155P43

lemma MidD1155P45 : Rows midTest 1155 1073741824 1 1 27 34 :=
  Rows.join MidD1155P22 MidD1155P23

lemma MidD1155P46 : Rows midTest 1155 1073741824 1 1 25 34 :=
  Rows.join MidD1155P21 MidD1155P45

lemma MidD1155P47 : Rows midTest 1155 1073741824 1 1 34 47 :=
  Rows.join MidD1155P24 MidD1155P25

lemma MidD1155P48 : Rows midTest 1155 1073741824 1 1 47 98 :=
  Rows.join MidD1155P26 MidD1155P27

lemma MidD1155P49 : Rows midTest 1155 1073741824 1 1 34 98 :=
  Rows.join MidD1155P47 MidD1155P48

lemma MidD1155P50 : Rows midTest 1155 1073741824 1 1 25 98 :=
  Rows.join MidD1155P46 MidD1155P49

lemma MidD1155P51 : Rows midTest 1155 1073741824 1 1 14 98 :=
  Rows.join MidD1155P44 MidD1155P50

lemma MidD1155P52 : Rows midTest 1155 1073741824 1 1 1 98 :=
  Rows.join MidD1155P39 MidD1155P51

lemma MidD1155 : Sweep midTest 1155 1073741824 1 1 :=
  swept MidD1155P52 (by decide +kernel)

lemma MidD1365P2 : Rows midTest 1365 1073741824 1 1 1 2 :=
  row_ok (n:=896) MidD1365P1 (by decide +kernel)

lemma MidD1365P27 : Rows midTest 1365 1073741824 1 1 2 4 :=
  Rows.join MidD1365P3 MidD1365P4

lemma MidD1365P28 : Rows midTest 1365 1073741824 1 1 1 4 :=
  Rows.join MidD1365P2 MidD1365P27

lemma MidD1365P29 : Rows midTest 1365 1073741824 1 1 5 7 :=
  Rows.join MidD1365P6 MidD1365P7

lemma MidD1365P30 : Rows midTest 1365 1073741824 1 1 4 7 :=
  Rows.join MidD1365P5 MidD1365P29

lemma MidD1365P31 : Rows midTest 1365 1073741824 1 1 1 7 :=
  Rows.join MidD1365P28 MidD1365P30

lemma MidD1365P32 : Rows midTest 1365 1073741824 1 1 8 10 :=
  Rows.join MidD1365P9 MidD1365P10

lemma MidD1365P33 : Rows midTest 1365 1073741824 1 1 7 10 :=
  Rows.join MidD1365P8 MidD1365P32

lemma MidD1365P34 : Rows midTest 1365 1073741824 1 1 11 13 :=
  Rows.join MidD1365P12 MidD1365P13

lemma MidD1365P35 : Rows midTest 1365 1073741824 1 1 10 13 :=
  Rows.join MidD1365P11 MidD1365P34

lemma MidD1365P36 : Rows midTest 1365 1073741824 1 1 7 13 :=
  Rows.join MidD1365P33 MidD1365P35

lemma MidD1365P37 : Rows midTest 1365 1073741824 1 1 1 13 :=
  Rows.join MidD1365P31 MidD1365P36

lemma MidD1365P38 : Rows midTest 1365 1073741824 1 1 14 18 :=
  Rows.join MidD1365P15 MidD1365P16

lemma MidD1365P39 : Rows midTest 1365 1073741824 1 1 13 18 :=
  Rows.join MidD1365P14 MidD1365P38

lemma MidD1365P40 : Rows midTest 1365 1073741824 1 1 20 24 :=
  Rows.join MidD1365P18 MidD1365P19

lemma MidD1365P41 : Rows midTest 1365 1073741824 1 1 18 24 :=
  Rows.join MidD1365P17 MidD1365P40

lemma MidD1365P42 : Rows midTest 1365 1073741824 1 1 13 24 :=
  Rows.join MidD1365P39 MidD1365P41

lemma MidD1365P43 : Rows midTest 1365 1073741824 1 1 26 32 :=
  Rows.join MidD1365P21 MidD1365P22

lemma MidD1365P44 : Rows midTest 1365 1073741824 1 1 24 32 :=
  Rows.join MidD1365P20 MidD1365P43

lemma MidD1365P45 : Rows midTest 1365 1073741824 1 1 32 45 :=
  Rows.join MidD1365P23 MidD1365P24

lemma MidD1365P46 : Rows midTest 1365 1073741824 1 1 45 93 :=
  Rows.join MidD1365P25 MidD1365P26

lemma MidD1365P47 : Rows midTest 1365 1073741824 1 1 32 93 :=
  Rows.join MidD1365P45 MidD1365P46

lemma MidD1365P48 : Rows midTest 1365 1073741824 1 1 24 93 :=
  Rows.join MidD1365P44 MidD1365P47

lemma MidD1365P49 : Rows midTest 1365 1073741824 1 1 13 93 :=
  Rows.join MidD1365P42 MidD1365P48

lemma MidD1365P50 : Rows midTest 1365 1073741824 1 1 1 93 :=
  Rows.join MidD1365P37 MidD1365P49

lemma MidD1365 : Sweep midTest 1365 1073741824 1 1 :=
  swept MidD1365P50 (by decide +kernel)

lemma MidD1430P2 : Rows midTest 1430 1073741824 1 1 1 2 :=
  row_ok (n:=896) MidD1430P1 (by decide +kernel)

lemma MidD1430P28 : Rows midTest 1430 1073741824 1 1 2 4 :=
  Rows.join MidD1430P3 MidD1430P4

lemma MidD1430P29 : Rows midTest 1430 1073741824 1 1 1 4 :=
  Rows.join MidD1430P2 MidD1430P28

lemma MidD1430P30 : Rows midTest 1430 1073741824 1 1 5 7 :=
  Rows.join MidD1430P6 MidD1430P7

lemma MidD1430P31 : Rows midTest 1430 1073741824 1 1 4 7 :=
  Rows.join MidD1430P5 MidD1430P30

lemma MidD1430P32 : Rows midTest 1430 1073741824 1 1 1 7 :=
  Rows.join MidD1430P29 MidD1430P31

lemma MidD1430P33 : Rows midTest 1430 1073741824 1 1 8 10 :=
  Rows.join MidD1430P9 MidD1430P10

lemma MidD1430P34 : Rows midTest 1430 1073741824 1 1 7 10 :=
  Rows.join MidD1430P8 MidD1430P33

lemma MidD1430P35 : Rows midTest 1430 1073741824 1 1 10 12 :=
  Rows.join MidD1430P11 MidD1430P12

lemma MidD1430P36 : Rows midTest 1430 1073741824 1 1 12 14 :=
  Rows.join MidD1430P13 MidD1430P14

lemma MidD1430P37 : Rows midTest 1430 1073741824 1 1 10 14 :=
  Rows.join MidD1430P35 MidD1430P36

lemma MidD1430P38 : Rows midTest 1430 1073741824 1 1 7 14 :=
  Rows.join MidD1430P34 MidD1430P37

lemma MidD1430P39 : Rows midTest 1430 1073741824 1 1 1 14 :=
  Rows.join MidD1430P32 MidD1430P38

lemma MidD1430P40 : Rows midTest 1430 1073741824 1 1 15 19 :=
  Rows.join MidD1430P16 MidD1430P17

lemma MidD1430P41 : Rows midTest 1430 1073741824 1 1 14 19 :=
  Rows.join MidD1430P15 MidD1430P40

lemma MidD1430P42 : Rows midTest 1430 1073741824 1 1 20 23 :=
  Rows.join MidD1430P19 MidD1430P20

lemma MidD1430P43 : Rows midTest 1430 1073741824 1 1 19 23 :=
  Rows.join MidD1430P18 MidD1430P42

lemma MidD1430P44 : Rows midTest 1430 1073741824 1 1 14 23 :=
  Rows.join MidD1430P41 MidD1430P43

lemma MidD1430P45 : Rows midTest 1430 1073741824 1 1 25 32 :=
  Rows.join MidD1430P22 MidD1430P23

lemma MidD1430P46 : Rows midTest 1430 1073741824 1 1 23 32 :=
  Rows.join MidD1430P21 MidD1430P45

lemma MidD1430P47 : Rows midTest 1430 1073741824 1 1 32 44 :=
  Rows.join MidD1430P24 MidD1430P25

lemma MidD1430P48 : Rows midTest 1430 1073741824 1 1 44 91 :=
  Rows.join MidD1430P26 MidD1430P27

lemma MidD1430P49 : Rows midTest 1430 1073741824 1 1 32 91 :=
  Rows.join MidD1430P47 MidD1430P48

lemma MidD1430P50 : Rows midTest 1430 1073741824 1 1 23 91 :=
  Rows.join MidD1430P46 MidD1430P49

lemma MidD1430P51 : Rows midTest 1430 1073741824 1 1 14 91 :=
  Rows.join MidD1430P44 MidD1430P50

lemma MidD1430P52 : Rows midTest 1430 1073741824 1 1 1 91 :=
  Rows.join MidD1430P39 MidD1430P51

lemma MidD1430 : Sweep midTest 1430 1073741824 1 1 :=
  swept MidD1430P52 (by decide +kernel)

lemma MidD2002P2 : Rows midTest 2002 1073741824 1 1 1 2 :=
  row_ok (n:=768) MidD2002P1 (by decide +kernel)

lemma MidD2002P26 : Rows midTest 2002 1073741824 1 1 2 4 :=
  Rows.join MidD2002P3 MidD2002P4

lemma MidD2002P27 : Rows midTest 2002 1073741824 1 1 1 4 :=
  Rows.join MidD2002P2 MidD2002P26

lemma MidD2002P28 : Rows midTest 2002 1073741824 1 1 5 7 :=
  Rows.join MidD2002P6 MidD2002P7

lemma MidD2002P29 : Rows midTest 2002 1073741824 1 1 4 7 :=
  Rows.join MidD2002P5 MidD2002P28

lemma MidD2002P30 : Rows midTest 2002 1073741824 1 1 1 7 :=
  Rows.join MidD2002P27 MidD2002P29

lemma MidD2002P31 : Rows midTest 2002 1073741824 1 1 8 10 :=
  Rows.join MidD2002P9 MidD2002P10

lemma MidD2002P32 : Rows midTest 2002 1073741824 1 1 7 10 :=
  Rows.join MidD2002P8 MidD2002P31

lemma MidD2002P33 : Rows midTest 2002 1073741824 1 1 11 13 :=
  Rows.join MidD2002P12 MidD2002P13

lemma MidD2002P34 : Rows midTest 2002 1073741824 1 1 10 13 :=
  Rows.join MidD2002P11 MidD2002P33

lemma MidD2002P35 : Rows midTest 2002 1073741824 1 1 7 13 :=
  Rows.join MidD2002P32 MidD2002P34

lemma MidD2002P36 : Rows midTest 2002 1073741824 1 1 1 13 :=
  Rows.join MidD2002P30 MidD2002P35

lemma MidD2002P37 : Rows midTest 2002 1073741824 1 1 14 18 :=
  Rows.join MidD2002P15 MidD2002P16

lemma MidD2002P38 : Rows midTest 2002 1073741824 1 1 13 18 :=
  Rows.join MidD2002P14 MidD2002P37

lemma MidD2002P39 : Rows midTest 2002 1073741824 1 1 19 23 :=
  Rows.join MidD2002P18 MidD2002P19

lemma MidD2002P40 : Rows midTest 2002 1073741824 1 1 18 23 :=
  Rows.join MidD2002P17 MidD2002P39

lemma MidD2002P41 : Rows midTest 2002 1073741824 1 1 13 23 :=
  Rows.join MidD2002P38 MidD2002P40

lemma MidD2002P42 : Rows midTest 2002 1073741824 1 1 25 33 :=
  Rows.join MidD2002P21 MidD2002P22

lemma MidD2002P43 : Rows midTest 2002 1073741824 1 1 23 33 :=
  Rows.join MidD2002P20 MidD2002P42

lemma MidD2002P44 : Rows midTest 2002 1073741824 1 1 40 82 :=
  Rows.join MidD2002P24 MidD2002P25

lemma MidD2002P45 : Rows midTest 2002 1073741824 1 1 33 82 :=
  Rows.join MidD2002P23 MidD2002P44

lemma MidD2002P46 : Rows midTest 2002 1073741824 1 1 23 82 :=
  Rows.join MidD2002P43 MidD2002P45

lemma MidD2002P47 : Rows midTest 2002 1073741824 1 1 13 82 :=
  Rows.join MidD2002P41 MidD2002P46

lemma MidD2002P48 : Rows midTest 2002 1073741824 1 1 1 82 :=
  Rows.join MidD2002P36 MidD2002P47

lemma MidD2002 : Sweep midTest 2002 1073741824 1 1 :=
  swept MidD2002P48 (by decide +kernel)

lemma MidD2145P2 : Rows midTest 2145 1073741824 1 1 1 2 :=
  row_ok (n:=768) MidD2145P1 (by decide +kernel)

lemma MidD2145P26 : Rows midTest 2145 1073741824 1 1 2 4 :=
  Rows.join MidD2145P3 MidD2145P4

lemma MidD2145P27 : Rows midTest 2145 1073741824 1 1 1 4 :=
  Rows.join MidD2145P2 MidD2145P26

lemma MidD2145P28 : Rows midTest 2145 1073741824 1 1 5 7 :=
  Rows.join MidD2145P6 MidD2145P7

lemma MidD2145P29 : Rows midTest 2145 1073741824 1 1 4 7 :=
  Rows.join MidD2145P5 MidD2145P28

lemma MidD2145P30 : Rows midTest 2145 1073741824 1 1 1 7 :=
  Rows.join MidD2145P27 MidD2145P29

lemma MidD2145P31 : Rows midTest 2145 1073741824 1 1 8 10 :=
  Rows.join MidD2145P9 MidD2145P10

lemma MidD2145P32 : Rows midTest 2145 1073741824 1 1 7 10 :=
  Rows.join MidD2145P8 MidD2145P31

lemma MidD2145P33 : Rows midTest 2145 1073741824 1 1 11 13 :=
  Rows.join MidD2145P12 MidD2145P13

lemma MidD2145P34 : Rows midTest 2145 1073741824 1 1 10 13 :=
  Rows.join MidD2145P11 MidD2145P33

lemma MidD2145P35 : Rows midTest 2145 1073741824 1 1 7 13 :=
  Rows.join MidD2145P32 MidD2145P34

lemma MidD2145P36 : Rows midTest 2145 1073741824 1 1 1 13 :=
  Rows.join MidD2145P30 MidD2145P35

lemma MidD2145P37 : Rows midTest 2145 1073741824 1 1 14 18 :=
  Rows.join MidD2145P15 MidD2145P16

lemma MidD2145P38 : Rows midTest 2145 1073741824 1 1 13 18 :=
  Rows.join MidD2145P14 MidD2145P37

lemma MidD2145P39 : Rows midTest 2145 1073741824 1 1 19 22 :=
  Rows.join MidD2145P18 MidD2145P19

lemma MidD2145P40 : Rows midTest 2145 1073741824 1 1 18 22 :=
  Rows.join MidD2145P17 MidD2145P39

lemma MidD2145P41 : Rows midTest 2145 1073741824 1 1 13 22 :=
  Rows.join MidD2145P38 MidD2145P40

lemma MidD2145P42 : Rows midTest 2145 1073741824 1 1 25 32 :=
  Rows.join MidD2145P21 MidD2145P22

lemma MidD2145P43 : Rows midTest 2145 1073741824 1 1 22 32 :=
  Rows.join MidD2145P20 MidD2145P42

lemma MidD2145P44 : Rows midTest 2145 1073741824 1 1 39 80 :=
  Rows.join MidD2145P24 MidD2145P25

lemma MidD2145P45 : Rows midTest 2145 1073741824 1 1 32 80 :=
  Rows.join MidD2145P23 MidD2145P44

lemma MidD2145P46 : Rows midTest 2145 1073741824 1 1 22 80 :=
  Rows.join MidD2145P43 MidD2145P45

lemma MidD2145P47 : Rows midTest 2145 1073741824 1 1 13 80 :=
  Rows.join MidD2145P41 MidD2145P46

lemma MidD2145P48 : Rows midTest 2145 1073741824 1 1 1 80 :=
  Rows.join MidD2145P36 MidD2145P47

lemma MidD2145 : Sweep midTest 2145 1073741824 1 1 :=
  swept MidD2145P48 (by decide +kernel)

lemma MidD2310P2 : Rows midTest 2310 1073741824 1 1 1 2 :=
  row_ok (n:=704) MidD2310P1 (by decide +kernel)

lemma MidD2310P25 : Rows midTest 2310 1073741824 1 1 1 3 :=
  Rows.join MidD2310P2 MidD2310P3

lemma MidD2310P26 : Rows midTest 2310 1073741824 1 1 4 6 :=
  Rows.join MidD2310P5 MidD2310P6

lemma MidD2310P27 : Rows midTest 2310 1073741824 1 1 3 6 :=
  Rows.join MidD2310P4 MidD2310P26

lemma MidD2310P28 : Rows midTest 2310 1073741824 1 1 1 6 :=
  Rows.join MidD2310P25 MidD2310P27

lemma MidD2310P29 : Rows midTest 2310 1073741824 1 1 7 9 :=
  Rows.join MidD2310P8 MidD2310P9

lemma MidD2310P30 : Rows midTest 2310 1073741824 1 1 6 9 :=
  Rows.join MidD2310P7 MidD2310P29

lemma MidD2310P31 : Rows midTest 2310 1073741824 1 1 10 12 :=
  Rows.join MidD2310P11 MidD2310P12

lemma MidD2310P32 : Rows midTest 2310 1073741824 1 1 9 12 :=
  Rows.join MidD2310P10 MidD2310P31

lemma MidD2310P33 : Rows midTest 2310 1073741824 1 1 6 12 :=
  Rows.join MidD2310P30 MidD2310P32

lemma MidD2310P34 : Rows midTest 2310 1073741824 1 1 1 12 :=
  Rows.join MidD2310P28 MidD2310P33

lemma MidD2310P35 : Rows midTest 2310 1073741824 1 1 13 17 :=
  Rows.join MidD2310P14 MidD2310P15

lemma MidD2310P36 : Rows midTest 2310 1073741824 1 1 12 17 :=
  Rows.join MidD2310P13 MidD2310P35

lemma MidD2310P37 : Rows midTest 2310 1073741824 1 1 18 22 :=
  Rows.join MidD2310P17 MidD2310P18

lemma MidD2310P38 : Rows midTest 2310 1073741824 1 1 17 22 :=
  Rows.join MidD2310P16 MidD2310P37

lemma MidD2310P39 : Rows midTest 2310 1073741824 1 1 12 22 :=
  Rows.join MidD2310P36 MidD2310P38

lemma MidD2310P40 : Rows midTest 2310 1073741824 1 1 24 31 :=
  Rows.join MidD2310P20 MidD2310P21

lemma MidD2310P41 : Rows midTest 2310 1073741824 1 1 22 31 :=
  Rows.join MidD2310P19 MidD2310P40

lemma MidD2310P42 : Rows midTest 2310 1073741824 1 1 38 78 :=
  Rows.join MidD2310P23 MidD2310P24

lemma MidD2310P43 : Rows midTest 2310 1073741824 1 1 31 78 :=
  Rows.join MidD2310P22 MidD2310P42

lemma MidD2310P44 : Rows midTest 2310 1073741824 1 1 22 78 :=
  Rows.join MidD2310P41 MidD2310P43

lemma MidD2310P45 : Rows midTest 2310 1073741824 1 1 12 78 :=
  Rows.join MidD2310P39 MidD2310P44

lemma MidD2310P46 : Rows midTest 2310 1073741824 1 1 1 78 :=
  Rows.join MidD2310P34 MidD2310P45

lemma MidD2310 : Sweep midTest 2310 1073741824 1 1 :=
  swept MidD2310P46 (by decide +kernel)

lemma MidD2730P2 : Rows midTest 2730 1073741824 1 1 1 2 :=
  row_ok (n:=640) MidD2730P1 (by decide +kernel)

lemma MidD2730P25 : Rows midTest 2730 1073741824 1 1 1 3 :=
  Rows.join MidD2730P2 MidD2730P3

lemma MidD2730P26 : Rows midTest 2730 1073741824 1 1 4 6 :=
  Rows.join MidD2730P5 MidD2730P6

lemma MidD2730P27 : Rows midTest 2730 1073741824 1 1 3 6 :=
  Rows.join MidD2730P4 MidD2730P26

lemma MidD2730P28 : Rows midTest 2730 1073741824 1 1 1 6 :=
  Rows.join MidD2730P25 MidD2730P27

lemma MidD2730P29 : Rows midTest 2730 1073741824 1 1 7 9 :=
  Rows.join MidD2730P8 MidD2730P9

lemma MidD2730P30 : Rows midTest 2730 1073741824 1 1 6 9 :=
  Rows.join MidD2730P7 MidD2730P29

lemma MidD2730P31 : Rows midTest 2730 1073741824 1 1 10 12 :=
  Rows.join MidD2730P11 MidD2730P12

lemma MidD2730P32 : Rows midTest 2730 1073741824 1 1 9 12 :=
  Rows.join MidD2730P10 MidD2730P31

lemma MidD2730P33 : Rows midTest 2730 1073741824 1 1 6 12 :=
  Rows.join MidD2730P30 MidD2730P32

lemma MidD2730P34 : Rows midTest 2730 1073741824 1 1 1 12 :=
  Rows.join MidD2730P28 MidD2730P33

lemma MidD2730P35 : Rows midTest 2730 1073741824 1 1 13 16 :=
  Rows.join MidD2730P14 MidD2730P15

lemma MidD2730P36 : Rows midTest 2730 1073741824 1 1 12 16 :=
  Rows.join MidD2730P13 MidD2730P35

lemma MidD2730P37 : Rows midTest 2730 1073741824 1 1 17 21 :=
  Rows.join MidD2730P17 MidD2730P18

lemma MidD2730P38 : Rows midTest 2730 1073741824 1 1 16 21 :=
  Rows.join MidD2730P16 MidD2730P37

lemma MidD2730P39 : Rows midTest 2730 1073741824 1 1 12 21 :=
  Rows.join MidD2730P36 MidD2730P38

lemma MidD2730P40 : Rows midTest 2730 1073741824 1 1 23 30 :=
  Rows.join MidD2730P20 MidD2730P21

lemma MidD2730P41 : Rows midTest 2730 1073741824 1 1 21 30 :=
  Rows.join MidD2730P19 MidD2730P40

lemma MidD2730P42 : Rows midTest 2730 1073741824 1 1 36 74 :=
  Rows.join MidD2730P23 MidD2730P24

lemma MidD2730P43 : Rows midTest 2730 1073741824 1 1 30 74 :=
  Rows.join MidD2730P22 MidD2730P42

lemma MidD2730P44 : Rows midTest 2730 1073741824 1 1 21 74 :=
  Rows.join MidD2730P41 MidD2730P43

lemma MidD2730P45 : Rows midTest 2730 1073741824 1 1 12 74 :=
  Rows.join MidD2730P39 MidD2730P44

lemma MidD2730P46 : Rows midTest 2730 1073741824 1 1 1 74 :=
  Rows.join MidD2730P34 MidD2730P45

lemma MidD2730 : Sweep midTest 2730 1073741824 1 1 :=
  swept MidD2730P46 (by decide +kernel)

lemma MidD3003P2 : Rows midTest 3003 1073741824 1 1 1 2 :=
  row_ok (n:=640) MidD3003P1 (by decide +kernel)

lemma MidD3003P25 : Rows midTest 3003 1073741824 1 1 1 3 :=
  Rows.join MidD3003P2 MidD3003P3

lemma MidD3003P26 : Rows midTest 3003 1073741824 1 1 4 6 :=
  Rows.join MidD3003P5 MidD3003P6

lemma MidD3003P27 : Rows midTest 3003 1073741824 1 1 3 6 :=
  Rows.join MidD3003P4 MidD3003P26

lemma MidD3003P28 : Rows midTest 3003 1073741824 1 1 1 6 :=
  Rows.join MidD3003P25 MidD3003P27

lemma MidD3003P29 : Rows midTest 3003 1073741824 1 1 7 9 :=
  Rows.join MidD3003P8 MidD3003P9

lemma MidD3003P30 : Rows midTest 3003 1073741824 1 1 6 9 :=
  Rows.join MidD3003P7 MidD3003P29

lemma MidD3003P31 : Rows midTest 3003 1073741824 1 1 10 12 :=
  Rows.join MidD3003P11 MidD3003P12

lemma MidD3003P32 : Rows midTest 3003 1073741824 1 1 9 12 :=
  Rows.join MidD3003P10 MidD3003P31

lemma MidD3003P33 : Rows midTest 3003 1073741824 1 1 6 12 :=
  Rows.join MidD3003P30 MidD3003P32

lemma MidD3003P34 : Rows midTest 3003 1073741824 1 1 1 12 :=
  Rows.join MidD3003P28 MidD3003P33

lemma MidD3003P35 : Rows midTest 3003 1073741824 1 1 13 16 :=
  Rows.join MidD3003P14 MidD3003P15

lemma MidD3003P36 : Rows midTest 3003 1073741824 1 1 12 16 :=
  Rows.join MidD3003P13 MidD3003P35

lemma MidD3003P37 : Rows midTest 3003 1073741824 1 1 17 20 :=
  Rows.join MidD3003P17 MidD3003P18

lemma MidD3003P38 : Rows midTest 3003 1073741824 1 1 16 20 :=
  Rows.join MidD3003P16 MidD3003P37

lemma MidD3003P39 : Rows midTest 3003 1073741824 1 1 12 20 :=
  Rows.join MidD3003P36 MidD3003P38

lemma MidD3003P40 : Rows midTest 3003 1073741824 1 1 22 29 :=
  Rows.join MidD3003P20 MidD3003P21

lemma MidD3003P41 : Rows midTest 3003 1073741824 1 1 20 29 :=
  Rows.join MidD3003P19 MidD3003P40

lemma MidD3003P42 : Rows midTest 3003 1073741824 1 1 35 71 :=
  Rows.join MidD3003P23 MidD3003P24

lemma MidD3003P43 : Rows midTest 3003 1073741824 1 1 29 71 :=
  Rows.join MidD3003P22 MidD3003P42

lemma MidD3003P44 : Rows midTest 3003 1073741824 1 1 20 71 :=
  Rows.join MidD3003P41 MidD3003P43

lemma MidD3003P45 : Rows midTest 3003 1073741824 1 1 12 71 :=
  Rows.join MidD3003P39 MidD3003P44

lemma MidD3003P46 : Rows midTest 3003 1073741824 1 1 1 71 :=
  Rows.join MidD3003P34 MidD3003P45

lemma MidD3003 : Sweep midTest 3003 1073741824 1 1 :=
  swept MidD3003P46 (by decide +kernel)

lemma MidD4290P22 : Rows midTest 4290 1073741824 1 1 1 3 :=
  Rows.join MidD4290P1 MidD4290P2

lemma MidD4290P23 : Rows midTest 4290 1073741824 1 1 4 6 :=
  Rows.join MidD4290P4 MidD4290P5

lemma MidD4290P24 : Rows midTest 4290 1073741824 1 1 3 6 :=
  Rows.join MidD4290P3 MidD4290P23

lemma MidD4290P25 : Rows midTest 4290 1073741824 1 1 1 6 :=
  Rows.join MidD4290P22 MidD4290P24

lemma MidD4290P26 : Rows midTest 4290 1073741824 1 1 6 8 :=
  Rows.join MidD4290P6 MidD4290P7

lemma MidD4290P27 : Rows midTest 4290 1073741824 1 1 9 11 :=
  Rows.join MidD4290P9 MidD4290P10

lemma MidD4290P28 : Rows midTest 4290 1073741824 1 1 8 11 :=
  Rows.join MidD4290P8 MidD4290P27

lemma MidD4290P29 : Rows midTest 4290 1073741824 1 1 6 11 :=
  Rows.join MidD4290P26 MidD4290P28

lemma MidD4290P30 : Rows midTest 4290 1073741824 1 1 1 11 :=
  Rows.join MidD4290P25 MidD4290P29

lemma MidD4290P31 : Rows midTest 4290 1073741824 1 1 11 14 :=
  Rows.join MidD4290P11 MidD4290P12

lemma MidD4290P32 : Rows midTest 4290 1073741824 1 1 15 18 :=
  Rows.join MidD4290P14 MidD4290P15

lemma MidD4290P33 : Rows midTest 4290 1073741824 1 1 14 18 :=
  Rows.join MidD4290P13 MidD4290P32

lemma MidD4290P34 : Rows midTest 4290 1073741824 1 1 11 18 :=
  Rows.join MidD4290P31 MidD4290P33

lemma MidD4290P35 : Rows midTest 4290 1073741824 1 1 20 26 :=
  Rows.join MidD4290P17 MidD4290P18

lemma MidD4290P36 : Rows midTest 4290 1073741824 1 1 18 26 :=
  Rows.join MidD4290P16 MidD4290P35

lemma MidD4290P37 : Rows midTest 4290 1073741824 1 1 31 64 :=
  Rows.join MidD4290P20 MidD4290P21

lemma MidD4290P38 : Rows midTest 4290 1073741824 1 1 26 64 :=
  Rows.join MidD4290P19 MidD4290P37

lemma MidD4290P39 : Rows midTest 4290 1073741824 1 1 18 64 :=
  Rows.join MidD4290P36 MidD4290P38

lemma MidD4290P40 : Rows midTest 4290 1073741824 1 1 11 64 :=
  Rows.join MidD4290P34 MidD4290P39

lemma MidD4290P41 : Rows midTest 4290 1073741824 1 1 1 64 :=
  Rows.join MidD4290P30 MidD4290P40

lemma MidD4290 : Sweep midTest 4290 1073741824 1 1 :=
  swept MidD4290P41 (by decide +kernel)

lemma MidD5005P21 : Rows midTest 5005 1073741824 1 1 1 3 :=
  Rows.join MidD5005P1 MidD5005P2

lemma MidD5005P22 : Rows midTest 5005 1073741824 1 1 4 6 :=
  Rows.join MidD5005P4 MidD5005P5

lemma MidD5005P23 : Rows midTest 5005 1073741824 1 1 3 6 :=
  Rows.join MidD5005P3 MidD5005P22

lemma MidD5005P24 : Rows midTest 5005 1073741824 1 1 1 6 :=
  Rows.join MidD5005P21 MidD5005P23

lemma MidD5005P25 : Rows midTest 5005 1073741824 1 1 6 8 :=
  Rows.join MidD5005P6 MidD5005P7

lemma MidD5005P26 : Rows midTest 5005 1073741824 1 1 9 11 :=
  Rows.join MidD5005P9 MidD5005P10

lemma MidD5005P27 : Rows midTest 5005 1073741824 1 1 8 11 :=
  Rows.join MidD5005P8 MidD5005P26

lemma MidD5005P28 : Rows midTest 5005 1073741824 1 1 6 11 :=
  Rows.join MidD5005P25 MidD5005P27

lemma MidD5005P29 : Rows midTest 5005 1073741824 1 1 1 11 :=
  Rows.join MidD5005P24 MidD5005P28

lemma MidD5005P30 : Rows midTest 5005 1073741824 1 1 11 14 :=
  Rows.join MidD5005P11 MidD5005P12

lemma MidD5005P31 : Rows midTest 5005 1073741824 1 1 15 19 :=
  Rows.join MidD5005P14 MidD5005P15

lemma MidD5005P32 : Rows midTest 5005 1073741824 1 1 14 19 :=
  Rows.join MidD5005P13 MidD5005P31

lemma MidD5005P33 : Rows midTest 5005 1073741824 1 1 11 19 :=
  Rows.join MidD5005P30 MidD5005P32

lemma MidD5005P34 : Rows midTest 5005 1073741824 1 1 19 24 :=
  Rows.join MidD5005P16 MidD5005P17

lemma MidD5005P35 : Rows midTest 5005 1073741824 1 1 29 60 :=
  Rows.join MidD5005P19 MidD5005P20

lemma MidD5005P36 : Rows midTest 5005 1073741824 1 1 24 60 :=
  Rows.join MidD5005P18 MidD5005P35

lemma MidD5005P37 : Rows midTest 5005 1073741824 1 1 19 60 :=
  Rows.join MidD5005P34 MidD5005P36

lemma MidD5005P38 : Rows midTest 5005 1073741824 1 1 11 60 :=
  Rows.join MidD5005P33 MidD5005P37

lemma MidD5005P39 : Rows midTest 5005 1073741824 1 1 1 60 :=
  Rows.join MidD5005P29 MidD5005P38

lemma MidD5005 : Sweep midTest 5005 1073741824 1 1 :=
  swept MidD5005P39 (by decide +kernel)

lemma MidD6006P21 : Rows midTest 6006 1073741824 1 1 1 3 :=
  Rows.join MidD6006P1 MidD6006P2

lemma MidD6006P22 : Rows midTest 6006 1073741824 1 1 4 6 :=
  Rows.join MidD6006P4 MidD6006P5

lemma MidD6006P23 : Rows midTest 6006 1073741824 1 1 3 6 :=
  Rows.join MidD6006P3 MidD6006P22

lemma MidD6006P24 : Rows midTest 6006 1073741824 1 1 1 6 :=
  Rows.join MidD6006P21 MidD6006P23

lemma MidD6006P25 : Rows midTest 6006 1073741824 1 1 6 8 :=
  Rows.join MidD6006P6 MidD6006P7

lemma MidD6006P26 : Rows midTest 6006 1073741824 1 1 9 11 :=
  Rows.join MidD6006P9 MidD6006P10

lemma MidD6006P27 : Rows midTest 6006 1073741824 1 1 8 11 :=
  Rows.join MidD6006P8 MidD6006P26

lemma MidD6006P28 : Rows midTest 6006 1073741824 1 1 6 11 :=
  Rows.join MidD6006P25 MidD6006P27

lemma MidD6006P29 : Rows midTest 6006 1073741824 1 1 1 11 :=
  Rows.join MidD6006P24 MidD6006P28

lemma MidD6006P30 : Rows midTest 6006 1073741824 1 1 11 14 :=
  Rows.join MidD6006P11 MidD6006P12

lemma MidD6006P31 : Rows midTest 6006 1073741824 1 1 15 18 :=
  Rows.join MidD6006P14 MidD6006P15

lemma MidD6006P32 : Rows midTest 6006 1073741824 1 1 14 18 :=
  Rows.join MidD6006P13 MidD6006P31

lemma MidD6006P33 : Rows midTest 6006 1073741824 1 1 11 18 :=
  Rows.join MidD6006P30 MidD6006P32

lemma MidD6006P34 : Rows midTest 6006 1073741824 1 1 18 23 :=
  Rows.join MidD6006P16 MidD6006P17

lemma MidD6006P35 : Rows midTest 6006 1073741824 1 1 28 57 :=
  Rows.join MidD6006P19 MidD6006P20

lemma MidD6006P36 : Rows midTest 6006 1073741824 1 1 23 57 :=
  Rows.join MidD6006P18 MidD6006P35

lemma MidD6006P37 : Rows midTest 6006 1073741824 1 1 18 57 :=
  Rows.join MidD6006P34 MidD6006P36

end Neighbours.Sieve
