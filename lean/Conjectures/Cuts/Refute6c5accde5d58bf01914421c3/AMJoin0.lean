import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMTest00
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMTest01
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMTest02
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMTest03
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMTest04

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMJoin0.
-/
namespace Neighbours.Sieve

lemma MidD1P3 : Span midTest 1 1 1 0 32768 :=
  Span.join MidD1P1 MidD1P2

lemma MidD1P4 : Rows midTest 1 1073741824 1 1 1 2 :=
  row_ok (n:=32768) MidD1P3 (by decide +kernel)

lemma MidD1P6 : Rows midTest 1 1073741824 1 1 2 3 :=
  row_ok (n:=11648) MidD1P5 (by decide +kernel)

lemma MidD1P8 : Rows midTest 1 1073741824 1 1 3 4 :=
  row_ok (n:=6336) MidD1P7 (by decide +kernel)

lemma MidD1P10 : Rows midTest 1 1073741824 1 1 4 5 :=
  row_ok (n:=4096) MidD1P9 (by decide +kernel)

lemma MidD1P12 : Rows midTest 1 1073741824 1 1 5 6 :=
  row_ok (n:=2944) MidD1P11 (by decide +kernel)

lemma MidD1P14 : Rows midTest 1 1073741824 1 1 6 7 :=
  row_ok (n:=2240) MidD1P13 (by decide +kernel)

lemma MidD1P16 : Rows midTest 1 1073741824 1 1 7 8 :=
  row_ok (n:=1792) MidD1P15 (by decide +kernel)

lemma MidD1P18 : Rows midTest 1 1073741824 1 1 8 9 :=
  row_ok (n:=1472) MidD1P17 (by decide +kernel)

lemma MidD1P20 : Rows midTest 1 1073741824 1 1 9 10 :=
  row_ok (n:=1216) MidD1P19 (by decide +kernel)

lemma MidD1P22 : Rows midTest 1 1073741824 1 1 10 11 :=
  row_ok (n:=1088) MidD1P21 (by decide +kernel)

lemma MidD1P24 : Rows midTest 1 1073741824 1 1 11 12 :=
  row_ok (n:=960) MidD1P23 (by decide +kernel)

lemma MidD1P26 : Rows midTest 1 1073741824 1 1 12 13 :=
  row_ok (n:=832) MidD1P25 (by decide +kernel)

lemma MidD1P28 : Rows midTest 1 1073741824 1 1 13 14 :=
  row_ok (n:=704) MidD1P27 (by decide +kernel)

lemma MidD1P30 : Rows midTest 1 1073741824 1 1 14 15 :=
  row_ok (n:=640) MidD1P29 (by decide +kernel)

lemma MidD1P32 : Rows midTest 1 1073741824 1 1 15 16 :=
  row_ok (n:=576) MidD1P31 (by decide +kernel)

lemma MidD1P75 : Rows midTest 1 1073741824 1 1 2 4 :=
  Rows.join MidD1P6 MidD1P8

lemma MidD1P76 : Rows midTest 1 1073741824 1 1 1 4 :=
  Rows.join MidD1P4 MidD1P75

lemma MidD1P77 : Rows midTest 1 1073741824 1 1 4 6 :=
  Rows.join MidD1P10 MidD1P12

lemma MidD1P78 : Rows midTest 1 1073741824 1 1 6 8 :=
  Rows.join MidD1P14 MidD1P16

lemma MidD1P79 : Rows midTest 1 1073741824 1 1 4 8 :=
  Rows.join MidD1P77 MidD1P78

lemma MidD1P80 : Rows midTest 1 1073741824 1 1 1 8 :=
  Rows.join MidD1P76 MidD1P79

lemma MidD1P81 : Rows midTest 1 1073741824 1 1 9 11 :=
  Rows.join MidD1P20 MidD1P22

lemma MidD1P82 : Rows midTest 1 1073741824 1 1 8 11 :=
  Rows.join MidD1P18 MidD1P81

lemma MidD1P83 : Rows midTest 1 1073741824 1 1 11 13 :=
  Rows.join MidD1P24 MidD1P26

lemma MidD1P84 : Rows midTest 1 1073741824 1 1 13 15 :=
  Rows.join MidD1P28 MidD1P30

lemma MidD1P85 : Rows midTest 1 1073741824 1 1 11 15 :=
  Rows.join MidD1P83 MidD1P84

lemma MidD1P86 : Rows midTest 1 1073741824 1 1 8 15 :=
  Rows.join MidD1P82 MidD1P85

lemma MidD1P87 : Rows midTest 1 1073741824 1 1 1 15 :=
  Rows.join MidD1P80 MidD1P86

lemma MidD1P88 : Rows midTest 1 1073741824 1 1 16 20 :=
  Rows.join MidD1P33 MidD1P34

lemma MidD1P89 : Rows midTest 1 1073741824 1 1 15 20 :=
  Rows.join MidD1P32 MidD1P88

lemma MidD1P90 : Rows midTest 1 1073741824 1 1 20 24 :=
  Rows.join MidD1P35 MidD1P36

lemma MidD1P91 : Rows midTest 1 1073741824 1 1 24 28 :=
  Rows.join MidD1P37 MidD1P38

lemma MidD1P92 : Rows midTest 1 1073741824 1 1 20 28 :=
  Rows.join MidD1P90 MidD1P91

lemma MidD1P93 : Rows midTest 1 1073741824 1 1 15 28 :=
  Rows.join MidD1P89 MidD1P92

lemma MidD1P94 : Rows midTest 1 1073741824 1 1 30 36 :=
  Rows.join MidD1P40 MidD1P41

lemma MidD1P95 : Rows midTest 1 1073741824 1 1 28 36 :=
  Rows.join MidD1P39 MidD1P94

lemma MidD1P96 : Rows midTest 1 1073741824 1 1 36 42 :=
  Rows.join MidD1P42 MidD1P43

lemma MidD1P97 : Rows midTest 1 1073741824 1 1 42 48 :=
  Rows.join MidD1P44 MidD1P45

lemma MidD1P98 : Rows midTest 1 1073741824 1 1 36 48 :=
  Rows.join MidD1P96 MidD1P97

lemma MidD1P99 : Rows midTest 1 1073741824 1 1 28 48 :=
  Rows.join MidD1P95 MidD1P98

lemma MidD1P100 : Rows midTest 1 1073741824 1 1 15 48 :=
  Rows.join MidD1P93 MidD1P99

lemma MidD1P101 : Rows midTest 1 1073741824 1 1 1 48 :=
  Rows.join MidD1P87 MidD1P100

lemma MidD1P102 : Rows midTest 1 1073741824 1 1 51 59 :=
  Rows.join MidD1P47 MidD1P48

lemma MidD1P103 : Rows midTest 1 1073741824 1 1 48 59 :=
  Rows.join MidD1P46 MidD1P102

lemma MidD1P104 : Rows midTest 1 1073741824 1 1 59 67 :=
  Rows.join MidD1P49 MidD1P50

lemma MidD1P105 : Rows midTest 1 1073741824 1 1 67 77 :=
  Rows.join MidD1P51 MidD1P52

lemma MidD1P106 : Rows midTest 1 1073741824 1 1 59 77 :=
  Rows.join MidD1P104 MidD1P105

lemma MidD1P107 : Rows midTest 1 1073741824 1 1 48 77 :=
  Rows.join MidD1P103 MidD1P106

lemma MidD1P108 : Rows midTest 1 1073741824 1 1 83 94 :=
  Rows.join MidD1P54 MidD1P55

lemma MidD1P109 : Rows midTest 1 1073741824 1 1 77 94 :=
  Rows.join MidD1P53 MidD1P108

lemma MidD1P110 : Rows midTest 1 1073741824 1 1 94 109 :=
  Rows.join MidD1P56 MidD1P57

lemma MidD1P111 : Rows midTest 1 1073741824 1 1 109 127 :=
  Rows.join MidD1P58 MidD1P59

lemma MidD1P112 : Rows midTest 1 1073741824 1 1 94 127 :=
  Rows.join MidD1P110 MidD1P111

lemma MidD1P113 : Rows midTest 1 1073741824 1 1 77 127 :=
  Rows.join MidD1P109 MidD1P112

lemma MidD1P114 : Rows midTest 1 1073741824 1 1 48 127 :=
  Rows.join MidD1P107 MidD1P113

lemma MidD1P115 : Rows midTest 1 1073741824 1 1 139 162 :=
  Rows.join MidD1P61 MidD1P62

lemma MidD1P116 : Rows midTest 1 1073741824 1 1 127 162 :=
  Rows.join MidD1P60 MidD1P115

lemma MidD1P117 : Rows midTest 1 1073741824 1 1 162 196 :=
  Rows.join MidD1P63 MidD1P64

lemma MidD1P118 : Rows midTest 1 1073741824 1 1 196 237 :=
  Rows.join MidD1P65 MidD1P66

lemma MidD1P119 : Rows midTest 1 1073741824 1 1 162 237 :=
  Rows.join MidD1P117 MidD1P118

lemma MidD1P120 : Rows midTest 1 1073741824 1 1 127 237 :=
  Rows.join MidD1P116 MidD1P119

lemma MidD1P121 : Rows midTest 1 1073741824 1 1 237 280 :=
  Rows.join MidD1P67 MidD1P68

lemma MidD1P122 : Rows midTest 1 1073741824 1 1 280 351 :=
  Rows.join MidD1P69 MidD1P70

lemma MidD1P123 : Rows midTest 1 1073741824 1 1 237 351 :=
  Rows.join MidD1P121 MidD1P122

lemma MidD1P124 : Rows midTest 1 1073741824 1 1 351 493 :=
  Rows.join MidD1P71 MidD1P72

lemma MidD1P125 : Rows midTest 1 1073741824 1 1 493 1024 :=
  Rows.join MidD1P73 MidD1P74

lemma MidD1P126 : Rows midTest 1 1073741824 1 1 351 1024 :=
  Rows.join MidD1P124 MidD1P125

lemma MidD1P127 : Rows midTest 1 1073741824 1 1 237 1024 :=
  Rows.join MidD1P123 MidD1P126

lemma MidD1P128 : Rows midTest 1 1073741824 1 1 127 1024 :=
  Rows.join MidD1P120 MidD1P127

lemma MidD1P129 : Rows midTest 1 1073741824 1 1 48 1024 :=
  Rows.join MidD1P114 MidD1P128

lemma MidD1P130 : Rows midTest 1 1073741824 1 1 1 1024 :=
  Rows.join MidD1P101 MidD1P129

lemma MidD1 : Sweep midTest 1 1073741824 1 1 :=
  swept MidD1P130 (by decide +kernel)

lemma MidD2P3 : Span midTest 2 1 1 0 23232 :=
  Span.join MidD2P1 MidD2P2

lemma MidD2P4 : Rows midTest 2 1073741824 1 1 1 2 :=
  row_ok (n:=23232) MidD2P3 (by decide +kernel)

lemma MidD2P6 : Rows midTest 2 1073741824 1 1 2 3 :=
  row_ok (n:=8192) MidD2P5 (by decide +kernel)

lemma MidD2P8 : Rows midTest 2 1073741824 1 1 3 4 :=
  row_ok (n:=4480) MidD2P7 (by decide +kernel)

lemma MidD2P10 : Rows midTest 2 1073741824 1 1 4 5 :=
  row_ok (n:=2944) MidD2P9 (by decide +kernel)

lemma MidD2P12 : Rows midTest 2 1073741824 1 1 5 6 :=
  row_ok (n:=2112) MidD2P11 (by decide +kernel)

lemma MidD2P14 : Rows midTest 2 1073741824 1 1 6 7 :=
  row_ok (n:=1600) MidD2P13 (by decide +kernel)

lemma MidD2P16 : Rows midTest 2 1073741824 1 1 7 8 :=
  row_ok (n:=1280) MidD2P15 (by decide +kernel)

lemma MidD2P18 : Rows midTest 2 1073741824 1 1 8 9 :=
  row_ok (n:=1024) MidD2P17 (by decide +kernel)

lemma MidD2P20 : Rows midTest 2 1073741824 1 1 9 10 :=
  row_ok (n:=896) MidD2P19 (by decide +kernel)

lemma MidD2P22 : Rows midTest 2 1073741824 1 1 10 11 :=
  row_ok (n:=768) MidD2P21 (by decide +kernel)

lemma MidD2P24 : Rows midTest 2 1073741824 1 1 11 12 :=
  row_ok (n:=640) MidD2P23 (by decide +kernel)

lemma MidD2P26 : Rows midTest 2 1073741824 1 1 12 13 :=
  row_ok (n:=576) MidD2P25 (by decide +kernel)

lemma MidD2P68 : Rows midTest 2 1073741824 1 1 2 4 :=
  Rows.join MidD2P6 MidD2P8

lemma MidD2P69 : Rows midTest 2 1073741824 1 1 1 4 :=
  Rows.join MidD2P4 MidD2P68

lemma MidD2P70 : Rows midTest 2 1073741824 1 1 5 7 :=
  Rows.join MidD2P12 MidD2P14

lemma MidD2P71 : Rows midTest 2 1073741824 1 1 4 7 :=
  Rows.join MidD2P10 MidD2P70

lemma MidD2P72 : Rows midTest 2 1073741824 1 1 1 7 :=
  Rows.join MidD2P69 MidD2P71

lemma MidD2P73 : Rows midTest 2 1073741824 1 1 8 10 :=
  Rows.join MidD2P18 MidD2P20

lemma MidD2P74 : Rows midTest 2 1073741824 1 1 7 10 :=
  Rows.join MidD2P16 MidD2P73

lemma MidD2P75 : Rows midTest 2 1073741824 1 1 10 12 :=
  Rows.join MidD2P22 MidD2P24

lemma MidD2P76 : Rows midTest 2 1073741824 1 1 12 14 :=
  Rows.join MidD2P26 MidD2P27

lemma MidD2P77 : Rows midTest 2 1073741824 1 1 10 14 :=
  Rows.join MidD2P75 MidD2P76

lemma MidD2P78 : Rows midTest 2 1073741824 1 1 7 14 :=
  Rows.join MidD2P74 MidD2P77

lemma MidD2P79 : Rows midTest 2 1073741824 1 1 1 14 :=
  Rows.join MidD2P72 MidD2P78

lemma MidD2P80 : Rows midTest 2 1073741824 1 1 15 19 :=
  Rows.join MidD2P29 MidD2P30

lemma MidD2P81 : Rows midTest 2 1073741824 1 1 14 19 :=
  Rows.join MidD2P28 MidD2P80

lemma MidD2P82 : Rows midTest 2 1073741824 1 1 21 25 :=
  Rows.join MidD2P32 MidD2P33

lemma MidD2P83 : Rows midTest 2 1073741824 1 1 19 25 :=
  Rows.join MidD2P31 MidD2P82

lemma MidD2P84 : Rows midTest 2 1073741824 1 1 14 25 :=
  Rows.join MidD2P81 MidD2P83

lemma MidD2P85 : Rows midTest 2 1073741824 1 1 27 31 :=
  Rows.join MidD2P35 MidD2P36

lemma MidD2P86 : Rows midTest 2 1073741824 1 1 25 31 :=
  Rows.join MidD2P34 MidD2P85

lemma MidD2P87 : Rows midTest 2 1073741824 1 1 31 37 :=
  Rows.join MidD2P37 MidD2P38

lemma MidD2P88 : Rows midTest 2 1073741824 1 1 37 43 :=
  Rows.join MidD2P39 MidD2P40

lemma MidD2P89 : Rows midTest 2 1073741824 1 1 31 43 :=
  Rows.join MidD2P87 MidD2P88

lemma MidD2P90 : Rows midTest 2 1073741824 1 1 25 43 :=
  Rows.join MidD2P86 MidD2P89

lemma MidD2P91 : Rows midTest 2 1073741824 1 1 14 43 :=
  Rows.join MidD2P84 MidD2P90

lemma MidD2P92 : Rows midTest 2 1073741824 1 1 1 43 :=
  Rows.join MidD2P79 MidD2P91

lemma MidD2P93 : Rows midTest 2 1073741824 1 1 46 53 :=
  Rows.join MidD2P42 MidD2P43

lemma MidD2P94 : Rows midTest 2 1073741824 1 1 43 53 :=
  Rows.join MidD2P41 MidD2P93

lemma MidD2P95 : Rows midTest 2 1073741824 1 1 57 66 :=
  Rows.join MidD2P45 MidD2P46

lemma MidD2P96 : Rows midTest 2 1073741824 1 1 53 66 :=
  Rows.join MidD2P44 MidD2P95

lemma MidD2P97 : Rows midTest 2 1073741824 1 1 43 66 :=
  Rows.join MidD2P94 MidD2P96

lemma MidD2P98 : Rows midTest 2 1073741824 1 1 70 81 :=
  Rows.join MidD2P48 MidD2P49

lemma MidD2P99 : Rows midTest 2 1073741824 1 1 66 81 :=
  Rows.join MidD2P47 MidD2P98

lemma MidD2P100 : Rows midTest 2 1073741824 1 1 81 93 :=
  Rows.join MidD2P50 MidD2P51

lemma MidD2P101 : Rows midTest 2 1073741824 1 1 93 111 :=
  Rows.join MidD2P52 MidD2P53

lemma MidD2P102 : Rows midTest 2 1073741824 1 1 81 111 :=
  Rows.join MidD2P100 MidD2P101

lemma MidD2P103 : Rows midTest 2 1073741824 1 1 66 111 :=
  Rows.join MidD2P99 MidD2P102

lemma MidD2P104 : Rows midTest 2 1073741824 1 1 43 111 :=
  Rows.join MidD2P97 MidD2P103

lemma MidD2P105 : Rows midTest 2 1073741824 1 1 119 140 :=
  Rows.join MidD2P55 MidD2P56

lemma MidD2P106 : Rows midTest 2 1073741824 1 1 111 140 :=
  Rows.join MidD2P54 MidD2P105

lemma MidD2P107 : Rows midTest 2 1073741824 1 1 140 176 :=
  Rows.join MidD2P57 MidD2P58

lemma MidD2P108 : Rows midTest 2 1073741824 1 1 176 204 :=
  Rows.join MidD2P59 MidD2P60

lemma MidD2P109 : Rows midTest 2 1073741824 1 1 140 204 :=
  Rows.join MidD2P107 MidD2P108

lemma MidD2P110 : Rows midTest 2 1073741824 1 1 111 204 :=
  Rows.join MidD2P106 MidD2P109

lemma MidD2P111 : Rows midTest 2 1073741824 1 1 223 278 :=
  Rows.join MidD2P62 MidD2P63

lemma MidD2P112 : Rows midTest 2 1073741824 1 1 204 278 :=
  Rows.join MidD2P61 MidD2P111

lemma MidD2P113 : Rows midTest 2 1073741824 1 1 278 391 :=
  Rows.join MidD2P64 MidD2P65

lemma MidD2P114 : Rows midTest 2 1073741824 1 1 391 813 :=
  Rows.join MidD2P66 MidD2P67

lemma MidD2P115 : Rows midTest 2 1073741824 1 1 278 813 :=
  Rows.join MidD2P113 MidD2P114

lemma MidD2P116 : Rows midTest 2 1073741824 1 1 204 813 :=
  Rows.join MidD2P112 MidD2P115

lemma MidD2P117 : Rows midTest 2 1073741824 1 1 111 813 :=
  Rows.join MidD2P110 MidD2P116

lemma MidD2P118 : Rows midTest 2 1073741824 1 1 43 813 :=
  Rows.join MidD2P104 MidD2P117

lemma MidD2P119 : Rows midTest 2 1073741824 1 1 1 813 :=
  Rows.join MidD2P92 MidD2P118

lemma MidD2 : Sweep midTest 2 1073741824 1 1 :=
  swept MidD2P119 (by decide +kernel)

lemma MidD3P3 : Span midTest 3 1 1 0 18944 :=
  Span.join MidD3P1 MidD3P2

lemma MidD3P4 : Rows midTest 3 1073741824 1 1 1 2 :=
  row_ok (n:=18944) MidD3P3 (by decide +kernel)

lemma MidD3P6 : Rows midTest 3 1073741824 1 1 2 3 :=
  row_ok (n:=6720) MidD3P5 (by decide +kernel)

lemma MidD3P8 : Rows midTest 3 1073741824 1 1 3 4 :=
  row_ok (n:=3648) MidD3P7 (by decide +kernel)

lemma MidD3P10 : Rows midTest 3 1073741824 1 1 4 5 :=
  row_ok (n:=2368) MidD3P9 (by decide +kernel)

lemma MidD3P12 : Rows midTest 3 1073741824 1 1 5 6 :=
  row_ok (n:=1728) MidD3P11 (by decide +kernel)

lemma MidD3P14 : Rows midTest 3 1073741824 1 1 6 7 :=
  row_ok (n:=1344) MidD3P13 (by decide +kernel)

lemma MidD3P16 : Rows midTest 3 1073741824 1 1 7 8 :=
  row_ok (n:=1024) MidD3P15 (by decide +kernel)

lemma MidD3P18 : Rows midTest 3 1073741824 1 1 8 9 :=
  row_ok (n:=896) MidD3P17 (by decide +kernel)

lemma MidD3P20 : Rows midTest 3 1073741824 1 1 9 10 :=
  row_ok (n:=704) MidD3P19 (by decide +kernel)

lemma MidD3P22 : Rows midTest 3 1073741824 1 1 10 11 :=
  row_ok (n:=640) MidD3P21 (by decide +kernel)

lemma MidD3P24 : Rows midTest 3 1073741824 1 1 11 12 :=
  row_ok (n:=576) MidD3P23 (by decide +kernel)

lemma MidD3P66 : Rows midTest 3 1073741824 1 1 2 4 :=
  Rows.join MidD3P6 MidD3P8

lemma MidD3P67 : Rows midTest 3 1073741824 1 1 1 4 :=
  Rows.join MidD3P4 MidD3P66

lemma MidD3P68 : Rows midTest 3 1073741824 1 1 5 7 :=
  Rows.join MidD3P12 MidD3P14

lemma MidD3P69 : Rows midTest 3 1073741824 1 1 4 7 :=
  Rows.join MidD3P10 MidD3P68

lemma MidD3P70 : Rows midTest 3 1073741824 1 1 1 7 :=
  Rows.join MidD3P67 MidD3P69

lemma MidD3P71 : Rows midTest 3 1073741824 1 1 8 10 :=
  Rows.join MidD3P18 MidD3P20

lemma MidD3P72 : Rows midTest 3 1073741824 1 1 7 10 :=
  Rows.join MidD3P16 MidD3P71

lemma MidD3P73 : Rows midTest 3 1073741824 1 1 10 12 :=
  Rows.join MidD3P22 MidD3P24

lemma MidD3P74 : Rows midTest 3 1073741824 1 1 12 14 :=
  Rows.join MidD3P25 MidD3P26

lemma MidD3P75 : Rows midTest 3 1073741824 1 1 10 14 :=
  Rows.join MidD3P73 MidD3P74

lemma MidD3P76 : Rows midTest 3 1073741824 1 1 7 14 :=
  Rows.join MidD3P72 MidD3P75

lemma MidD3P77 : Rows midTest 3 1073741824 1 1 1 14 :=
  Rows.join MidD3P70 MidD3P76

lemma MidD3P78 : Rows midTest 3 1073741824 1 1 15 18 :=
  Rows.join MidD3P28 MidD3P29

lemma MidD3P79 : Rows midTest 3 1073741824 1 1 14 18 :=
  Rows.join MidD3P27 MidD3P78

lemma MidD3P80 : Rows midTest 3 1073741824 1 1 20 24 :=
  Rows.join MidD3P31 MidD3P32

lemma MidD3P81 : Rows midTest 3 1073741824 1 1 18 24 :=
  Rows.join MidD3P30 MidD3P80

lemma MidD3P82 : Rows midTest 3 1073741824 1 1 14 24 :=
  Rows.join MidD3P79 MidD3P81

lemma MidD3P83 : Rows midTest 3 1073741824 1 1 26 30 :=
  Rows.join MidD3P34 MidD3P35

lemma MidD3P84 : Rows midTest 3 1073741824 1 1 24 30 :=
  Rows.join MidD3P33 MidD3P83

lemma MidD3P85 : Rows midTest 3 1073741824 1 1 30 35 :=
  Rows.join MidD3P36 MidD3P37

lemma MidD3P86 : Rows midTest 3 1073741824 1 1 35 41 :=
  Rows.join MidD3P38 MidD3P39

lemma MidD3P87 : Rows midTest 3 1073741824 1 1 30 41 :=
  Rows.join MidD3P85 MidD3P86

lemma MidD3P88 : Rows midTest 3 1073741824 1 1 24 41 :=
  Rows.join MidD3P84 MidD3P87

lemma MidD3P89 : Rows midTest 3 1073741824 1 1 14 41 :=
  Rows.join MidD3P82 MidD3P88

lemma MidD3P90 : Rows midTest 3 1073741824 1 1 1 41 :=
  Rows.join MidD3P77 MidD3P89

lemma MidD3P91 : Rows midTest 3 1073741824 1 1 44 51 :=
  Rows.join MidD3P41 MidD3P42

lemma MidD3P92 : Rows midTest 3 1073741824 1 1 41 51 :=
  Rows.join MidD3P40 MidD3P91

lemma MidD3P93 : Rows midTest 3 1073741824 1 1 55 63 :=
  Rows.join MidD3P44 MidD3P45

lemma MidD3P94 : Rows midTest 3 1073741824 1 1 51 63 :=
  Rows.join MidD3P43 MidD3P93

lemma MidD3P95 : Rows midTest 3 1073741824 1 1 41 63 :=
  Rows.join MidD3P92 MidD3P94

lemma MidD3P96 : Rows midTest 3 1073741824 1 1 68 79 :=
  Rows.join MidD3P47 MidD3P48

lemma MidD3P97 : Rows midTest 3 1073741824 1 1 63 79 :=
  Rows.join MidD3P46 MidD3P96

lemma MidD3P98 : Rows midTest 3 1073741824 1 1 79 94 :=
  Rows.join MidD3P49 MidD3P50

lemma MidD3P99 : Rows midTest 3 1073741824 1 1 94 108 :=
  Rows.join MidD3P51 MidD3P52

lemma MidD3P100 : Rows midTest 3 1073741824 1 1 79 108 :=
  Rows.join MidD3P98 MidD3P99

lemma MidD3P101 : Rows midTest 3 1073741824 1 1 63 108 :=
  Rows.join MidD3P97 MidD3P100

lemma MidD3P102 : Rows midTest 3 1073741824 1 1 41 108 :=
  Rows.join MidD3P95 MidD3P101

lemma MidD3P103 : Rows midTest 3 1073741824 1 1 117 144 :=
  Rows.join MidD3P54 MidD3P55

lemma MidD3P104 : Rows midTest 3 1073741824 1 1 108 144 :=
  Rows.join MidD3P53 MidD3P103

lemma MidD3P105 : Rows midTest 3 1073741824 1 1 153 178 :=
  Rows.join MidD3P57 MidD3P58

lemma MidD3P106 : Rows midTest 3 1073741824 1 1 144 178 :=
  Rows.join MidD3P56 MidD3P105

lemma MidD3P107 : Rows midTest 3 1073741824 1 1 108 178 :=
  Rows.join MidD3P104 MidD3P106

lemma MidD3P108 : Rows midTest 3 1073741824 1 1 195 243 :=
  Rows.join MidD3P60 MidD3P61

lemma MidD3P109 : Rows midTest 3 1073741824 1 1 178 243 :=
  Rows.join MidD3P59 MidD3P108

lemma MidD3P110 : Rows midTest 3 1073741824 1 1 243 342 :=
  Rows.join MidD3P62 MidD3P63

lemma MidD3P111 : Rows midTest 3 1073741824 1 1 342 711 :=
  Rows.join MidD3P64 MidD3P65

lemma MidD3P112 : Rows midTest 3 1073741824 1 1 243 711 :=
  Rows.join MidD3P110 MidD3P111

lemma MidD3P113 : Rows midTest 3 1073741824 1 1 178 711 :=
  Rows.join MidD3P109 MidD3P112

lemma MidD3P114 : Rows midTest 3 1073741824 1 1 108 711 :=
  Rows.join MidD3P107 MidD3P113

lemma MidD3P115 : Rows midTest 3 1073741824 1 1 41 711 :=
  Rows.join MidD3P102 MidD3P114

lemma MidD3P116 : Rows midTest 3 1073741824 1 1 1 711 :=
  Rows.join MidD3P90 MidD3P115

lemma MidD3 : Sweep midTest 3 1073741824 1 1 :=
  swept MidD3P116 (by decide +kernel)

lemma MidD5P2 : Rows midTest 5 1073741824 1 1 1 2 :=
  row_ok (n:=14656) MidD5P1 (by decide +kernel)

lemma MidD5P4 : Rows midTest 5 1073741824 1 1 2 3 :=
  row_ok (n:=5184) MidD5P3 (by decide +kernel)

lemma MidD5P6 : Rows midTest 5 1073741824 1 1 3 4 :=
  row_ok (n:=2880) MidD5P5 (by decide +kernel)

lemma MidD5P8 : Rows midTest 5 1073741824 1 1 4 5 :=
  row_ok (n:=1856) MidD5P7 (by decide +kernel)

lemma MidD5P10 : Rows midTest 5 1073741824 1 1 5 6 :=
  row_ok (n:=1344) MidD5P9 (by decide +kernel)

lemma MidD5P12 : Rows midTest 5 1073741824 1 1 6 7 :=
  row_ok (n:=1024) MidD5P11 (by decide +kernel)

lemma MidD5P14 : Rows midTest 5 1073741824 1 1 7 8 :=
  row_ok (n:=832) MidD5P13 (by decide +kernel)

lemma MidD5P16 : Rows midTest 5 1073741824 1 1 8 9 :=
  row_ok (n:=704) MidD5P15 (by decide +kernel)

lemma MidD5P18 : Rows midTest 5 1073741824 1 1 9 10 :=
  row_ok (n:=576) MidD5P17 (by decide +kernel)

lemma MidD5P59 : Rows midTest 5 1073741824 1 1 2 4 :=
  Rows.join MidD5P4 MidD5P6

lemma MidD5P60 : Rows midTest 5 1073741824 1 1 1 4 :=
  Rows.join MidD5P2 MidD5P59

lemma MidD5P61 : Rows midTest 5 1073741824 1 1 5 7 :=
  Rows.join MidD5P10 MidD5P12

lemma MidD5P62 : Rows midTest 5 1073741824 1 1 4 7 :=
  Rows.join MidD5P8 MidD5P61

lemma MidD5P63 : Rows midTest 5 1073741824 1 1 1 7 :=
  Rows.join MidD5P60 MidD5P62

lemma MidD5P64 : Rows midTest 5 1073741824 1 1 8 10 :=
  Rows.join MidD5P16 MidD5P18

lemma MidD5P65 : Rows midTest 5 1073741824 1 1 7 10 :=
  Rows.join MidD5P14 MidD5P64

lemma MidD5P66 : Rows midTest 5 1073741824 1 1 11 13 :=
  Rows.join MidD5P20 MidD5P21

lemma MidD5P67 : Rows midTest 5 1073741824 1 1 10 13 :=
  Rows.join MidD5P19 MidD5P66

lemma MidD5P68 : Rows midTest 5 1073741824 1 1 7 13 :=
  Rows.join MidD5P65 MidD5P67

lemma MidD5P69 : Rows midTest 5 1073741824 1 1 1 13 :=
  Rows.join MidD5P63 MidD5P68

lemma MidD5P70 : Rows midTest 5 1073741824 1 1 14 16 :=
  Rows.join MidD5P23 MidD5P24

lemma MidD5P71 : Rows midTest 5 1073741824 1 1 13 16 :=
  Rows.join MidD5P22 MidD5P70

lemma MidD5P72 : Rows midTest 5 1073741824 1 1 18 22 :=
  Rows.join MidD5P26 MidD5P27

lemma MidD5P73 : Rows midTest 5 1073741824 1 1 16 22 :=
  Rows.join MidD5P25 MidD5P72

lemma MidD5P74 : Rows midTest 5 1073741824 1 1 13 22 :=
  Rows.join MidD5P71 MidD5P73

lemma MidD5P75 : Rows midTest 5 1073741824 1 1 24 28 :=
  Rows.join MidD5P29 MidD5P30

lemma MidD5P76 : Rows midTest 5 1073741824 1 1 22 28 :=
  Rows.join MidD5P28 MidD5P75

lemma MidD5P77 : Rows midTest 5 1073741824 1 1 30 35 :=
  Rows.join MidD5P32 MidD5P33

lemma MidD5P78 : Rows midTest 5 1073741824 1 1 28 35 :=
  Rows.join MidD5P31 MidD5P77

lemma MidD5P79 : Rows midTest 5 1073741824 1 1 22 35 :=
  Rows.join MidD5P76 MidD5P78

lemma MidD5P80 : Rows midTest 5 1073741824 1 1 13 35 :=
  Rows.join MidD5P74 MidD5P79

lemma MidD5P81 : Rows midTest 5 1073741824 1 1 1 35 :=
  Rows.join MidD5P69 MidD5P80

lemma MidD5P82 : Rows midTest 5 1073741824 1 1 38 45 :=
  Rows.join MidD5P35 MidD5P36

lemma MidD5P83 : Rows midTest 5 1073741824 1 1 35 45 :=
  Rows.join MidD5P34 MidD5P82

lemma MidD5P84 : Rows midTest 5 1073741824 1 1 49 58 :=
  Rows.join MidD5P38 MidD5P39

lemma MidD5P85 : Rows midTest 5 1073741824 1 1 45 58 :=
  Rows.join MidD5P37 MidD5P84

lemma MidD5P86 : Rows midTest 5 1073741824 1 1 35 58 :=
  Rows.join MidD5P83 MidD5P85

lemma MidD5P87 : Rows midTest 5 1073741824 1 1 63 72 :=
  Rows.join MidD5P41 MidD5P42

lemma MidD5P88 : Rows midTest 5 1073741824 1 1 58 72 :=
  Rows.join MidD5P40 MidD5P87

lemma MidD5P89 : Rows midTest 5 1073741824 1 1 79 91 :=
  Rows.join MidD5P44 MidD5P45

lemma MidD5P90 : Rows midTest 5 1073741824 1 1 72 91 :=
  Rows.join MidD5P43 MidD5P89

lemma MidD5P91 : Rows midTest 5 1073741824 1 1 58 91 :=
  Rows.join MidD5P88 MidD5P90

lemma MidD5P92 : Rows midTest 5 1073741824 1 1 35 91 :=
  Rows.join MidD5P86 MidD5P91

lemma MidD5P93 : Rows midTest 5 1073741824 1 1 99 122 :=
  Rows.join MidD5P47 MidD5P48

lemma MidD5P94 : Rows midTest 5 1073741824 1 1 91 122 :=
  Rows.join MidD5P46 MidD5P93

lemma MidD5P95 : Rows midTest 5 1073741824 1 1 130 150 :=
  Rows.join MidD5P50 MidD5P51

lemma MidD5P96 : Rows midTest 5 1073741824 1 1 122 150 :=
  Rows.join MidD5P49 MidD5P95

lemma MidD5P97 : Rows midTest 5 1073741824 1 1 91 150 :=
  Rows.join MidD5P94 MidD5P96

lemma MidD5P98 : Rows midTest 5 1073741824 1 1 164 205 :=
  Rows.join MidD5P53 MidD5P54

lemma MidD5P99 : Rows midTest 5 1073741824 1 1 150 205 :=
  Rows.join MidD5P52 MidD5P98

lemma MidD5P100 : Rows midTest 5 1073741824 1 1 205 288 :=
  Rows.join MidD5P55 MidD5P56

lemma MidD5P101 : Rows midTest 5 1073741824 1 1 288 599 :=
  Rows.join MidD5P57 MidD5P58

lemma MidD5P102 : Rows midTest 5 1073741824 1 1 205 599 :=
  Rows.join MidD5P100 MidD5P101

lemma MidD5P103 : Rows midTest 5 1073741824 1 1 150 599 :=
  Rows.join MidD5P99 MidD5P102

lemma MidD5P104 : Rows midTest 5 1073741824 1 1 91 599 :=
  Rows.join MidD5P97 MidD5P103

lemma MidD5P105 : Rows midTest 5 1073741824 1 1 35 599 :=
  Rows.join MidD5P92 MidD5P104

lemma MidD5P106 : Rows midTest 5 1073741824 1 1 1 599 :=
  Rows.join MidD5P81 MidD5P105

lemma MidD5 : Sweep midTest 5 1073741824 1 1 :=
  swept MidD5P106 (by decide +kernel)

lemma MidD6P2 : Rows midTest 6 1073741824 1 1 1 2 :=
  row_ok (n:=13440) MidD6P1 (by decide +kernel)

lemma MidD6P4 : Rows midTest 6 1073741824 1 1 2 3 :=
  row_ok (n:=4736) MidD6P3 (by decide +kernel)

lemma MidD6P6 : Rows midTest 6 1073741824 1 1 3 4 :=
  row_ok (n:=2624) MidD6P5 (by decide +kernel)

lemma MidD6P8 : Rows midTest 6 1073741824 1 1 4 5 :=
  row_ok (n:=1728) MidD6P7 (by decide +kernel)

lemma MidD6P10 : Rows midTest 6 1073741824 1 1 5 6 :=
  row_ok (n:=1216) MidD6P9 (by decide +kernel)

lemma MidD6P12 : Rows midTest 6 1073741824 1 1 6 7 :=
  row_ok (n:=960) MidD6P11 (by decide +kernel)

lemma MidD6P14 : Rows midTest 6 1073741824 1 1 7 8 :=
  row_ok (n:=768) MidD6P13 (by decide +kernel)

lemma MidD6P16 : Rows midTest 6 1073741824 1 1 8 9 :=
  row_ok (n:=640) MidD6P15 (by decide +kernel)

lemma MidD6P58 : Rows midTest 6 1073741824 1 1 2 4 :=
  Rows.join MidD6P4 MidD6P6

lemma MidD6P59 : Rows midTest 6 1073741824 1 1 1 4 :=
  Rows.join MidD6P2 MidD6P58

lemma MidD6P60 : Rows midTest 6 1073741824 1 1 5 7 :=
  Rows.join MidD6P10 MidD6P12

lemma MidD6P61 : Rows midTest 6 1073741824 1 1 4 7 :=
  Rows.join MidD6P8 MidD6P60

lemma MidD6P62 : Rows midTest 6 1073741824 1 1 1 7 :=
  Rows.join MidD6P59 MidD6P61

lemma MidD6P63 : Rows midTest 6 1073741824 1 1 8 10 :=
  Rows.join MidD6P16 MidD6P17

lemma MidD6P64 : Rows midTest 6 1073741824 1 1 7 10 :=
  Rows.join MidD6P14 MidD6P63

lemma MidD6P65 : Rows midTest 6 1073741824 1 1 11 13 :=
  Rows.join MidD6P19 MidD6P20

lemma MidD6P66 : Rows midTest 6 1073741824 1 1 10 13 :=
  Rows.join MidD6P18 MidD6P65

lemma MidD6P67 : Rows midTest 6 1073741824 1 1 7 13 :=
  Rows.join MidD6P64 MidD6P66

lemma MidD6P68 : Rows midTest 6 1073741824 1 1 1 13 :=
  Rows.join MidD6P62 MidD6P67

lemma MidD6P69 : Rows midTest 6 1073741824 1 1 14 16 :=
  Rows.join MidD6P22 MidD6P23

lemma MidD6P70 : Rows midTest 6 1073741824 1 1 13 16 :=
  Rows.join MidD6P21 MidD6P69

lemma MidD6P71 : Rows midTest 6 1073741824 1 1 18 22 :=
  Rows.join MidD6P25 MidD6P26

lemma MidD6P72 : Rows midTest 6 1073741824 1 1 16 22 :=
  Rows.join MidD6P24 MidD6P71

lemma MidD6P73 : Rows midTest 6 1073741824 1 1 13 22 :=
  Rows.join MidD6P70 MidD6P72

lemma MidD6P74 : Rows midTest 6 1073741824 1 1 24 28 :=
  Rows.join MidD6P28 MidD6P29

lemma MidD6P75 : Rows midTest 6 1073741824 1 1 22 28 :=
  Rows.join MidD6P27 MidD6P74

lemma MidD6P76 : Rows midTest 6 1073741824 1 1 30 35 :=
  Rows.join MidD6P31 MidD6P32

lemma MidD6P77 : Rows midTest 6 1073741824 1 1 28 35 :=
  Rows.join MidD6P30 MidD6P76

lemma MidD6P78 : Rows midTest 6 1073741824 1 1 22 35 :=
  Rows.join MidD6P75 MidD6P77

lemma MidD6P79 : Rows midTest 6 1073741824 1 1 13 35 :=
  Rows.join MidD6P73 MidD6P78

lemma MidD6P80 : Rows midTest 6 1073741824 1 1 1 35 :=
  Rows.join MidD6P68 MidD6P79

lemma MidD6P81 : Rows midTest 6 1073741824 1 1 38 44 :=
  Rows.join MidD6P34 MidD6P35

lemma MidD6P82 : Rows midTest 6 1073741824 1 1 35 44 :=
  Rows.join MidD6P33 MidD6P81

lemma MidD6P83 : Rows midTest 6 1073741824 1 1 48 55 :=
  Rows.join MidD6P37 MidD6P38

lemma MidD6P84 : Rows midTest 6 1073741824 1 1 44 55 :=
  Rows.join MidD6P36 MidD6P83

lemma MidD6P85 : Rows midTest 6 1073741824 1 1 35 55 :=
  Rows.join MidD6P82 MidD6P84

lemma MidD6P86 : Rows midTest 6 1073741824 1 1 59 68 :=
  Rows.join MidD6P40 MidD6P41

lemma MidD6P87 : Rows midTest 6 1073741824 1 1 55 68 :=
  Rows.join MidD6P39 MidD6P86

lemma MidD6P88 : Rows midTest 6 1073741824 1 1 75 86 :=
  Rows.join MidD6P43 MidD6P44

lemma MidD6P89 : Rows midTest 6 1073741824 1 1 68 86 :=
  Rows.join MidD6P42 MidD6P88

lemma MidD6P90 : Rows midTest 6 1073741824 1 1 55 86 :=
  Rows.join MidD6P87 MidD6P89

lemma MidD6P91 : Rows midTest 6 1073741824 1 1 35 86 :=
  Rows.join MidD6P85 MidD6P90

lemma MidD6P92 : Rows midTest 6 1073741824 1 1 93 114 :=
  Rows.join MidD6P46 MidD6P47

lemma MidD6P93 : Rows midTest 6 1073741824 1 1 86 114 :=
  Rows.join MidD6P45 MidD6P92

lemma MidD6P94 : Rows midTest 6 1073741824 1 1 122 141 :=
  Rows.join MidD6P49 MidD6P50

lemma MidD6P95 : Rows midTest 6 1073741824 1 1 114 141 :=
  Rows.join MidD6P48 MidD6P94

lemma MidD6P96 : Rows midTest 6 1073741824 1 1 86 141 :=
  Rows.join MidD6P93 MidD6P95

lemma MidD6P97 : Rows midTest 6 1073741824 1 1 154 193 :=
  Rows.join MidD6P52 MidD6P53

lemma MidD6P98 : Rows midTest 6 1073741824 1 1 141 193 :=
  Rows.join MidD6P51 MidD6P97

lemma MidD6P99 : Rows midTest 6 1073741824 1 1 193 271 :=
  Rows.join MidD6P54 MidD6P55

lemma MidD6P100 : Rows midTest 6 1073741824 1 1 271 564 :=
  Rows.join MidD6P56 MidD6P57

lemma MidD6P101 : Rows midTest 6 1073741824 1 1 193 564 :=
  Rows.join MidD6P99 MidD6P100

lemma MidD6P102 : Rows midTest 6 1073741824 1 1 141 564 :=
  Rows.join MidD6P98 MidD6P101

lemma MidD6P103 : Rows midTest 6 1073741824 1 1 86 564 :=
  Rows.join MidD6P96 MidD6P102

lemma MidD6P104 : Rows midTest 6 1073741824 1 1 35 564 :=
  Rows.join MidD6P91 MidD6P103

lemma MidD6P105 : Rows midTest 6 1073741824 1 1 1 564 :=
  Rows.join MidD6P80 MidD6P104

lemma MidD6 : Sweep midTest 6 1073741824 1 1 :=
  swept MidD6P105 (by decide +kernel)

lemma MidD7P2 : Rows midTest 7 1073741824 1 1 1 2 :=
  row_ok (n:=12416) MidD7P1 (by decide +kernel)

lemma MidD7P4 : Rows midTest 7 1073741824 1 1 2 3 :=
  row_ok (n:=4416) MidD7P3 (by decide +kernel)

lemma MidD7P6 : Rows midTest 7 1073741824 1 1 3 4 :=
  row_ok (n:=2432) MidD7P5 (by decide +kernel)

lemma MidD7P8 : Rows midTest 7 1073741824 1 1 4 5 :=
  row_ok (n:=1600) MidD7P7 (by decide +kernel)

lemma MidD7P10 : Rows midTest 7 1073741824 1 1 5 6 :=
  row_ok (n:=1152) MidD7P9 (by decide +kernel)

lemma MidD7P12 : Rows midTest 7 1073741824 1 1 6 7 :=
  row_ok (n:=896) MidD7P11 (by decide +kernel)

lemma MidD7P14 : Rows midTest 7 1073741824 1 1 7 8 :=
  row_ok (n:=704) MidD7P13 (by decide +kernel)

lemma MidD7P16 : Rows midTest 7 1073741824 1 1 8 9 :=
  row_ok (n:=576) MidD7P15 (by decide +kernel)

lemma MidD7P57 : Rows midTest 7 1073741824 1 1 2 4 :=
  Rows.join MidD7P4 MidD7P6

lemma MidD7P58 : Rows midTest 7 1073741824 1 1 1 4 :=
  Rows.join MidD7P2 MidD7P57

lemma MidD7P59 : Rows midTest 7 1073741824 1 1 5 7 :=
  Rows.join MidD7P10 MidD7P12

lemma MidD7P60 : Rows midTest 7 1073741824 1 1 4 7 :=
  Rows.join MidD7P8 MidD7P59

lemma MidD7P61 : Rows midTest 7 1073741824 1 1 1 7 :=
  Rows.join MidD7P58 MidD7P60

lemma MidD7P62 : Rows midTest 7 1073741824 1 1 8 10 :=
  Rows.join MidD7P16 MidD7P17

lemma MidD7P63 : Rows midTest 7 1073741824 1 1 7 10 :=
  Rows.join MidD7P14 MidD7P62

lemma MidD7P64 : Rows midTest 7 1073741824 1 1 11 13 :=
  Rows.join MidD7P19 MidD7P20

lemma MidD7P65 : Rows midTest 7 1073741824 1 1 10 13 :=
  Rows.join MidD7P18 MidD7P64

lemma MidD7P66 : Rows midTest 7 1073741824 1 1 7 13 :=
  Rows.join MidD7P63 MidD7P65

lemma MidD7P67 : Rows midTest 7 1073741824 1 1 1 13 :=
  Rows.join MidD7P61 MidD7P66

lemma MidD7P68 : Rows midTest 7 1073741824 1 1 14 16 :=
  Rows.join MidD7P22 MidD7P23

lemma MidD7P69 : Rows midTest 7 1073741824 1 1 13 16 :=
  Rows.join MidD7P21 MidD7P68

lemma MidD7P70 : Rows midTest 7 1073741824 1 1 18 22 :=
  Rows.join MidD7P25 MidD7P26

lemma MidD7P71 : Rows midTest 7 1073741824 1 1 16 22 :=
  Rows.join MidD7P24 MidD7P70

lemma MidD7P72 : Rows midTest 7 1073741824 1 1 13 22 :=
  Rows.join MidD7P69 MidD7P71

lemma MidD7P73 : Rows midTest 7 1073741824 1 1 24 28 :=
  Rows.join MidD7P28 MidD7P29

lemma MidD7P74 : Rows midTest 7 1073741824 1 1 22 28 :=
  Rows.join MidD7P27 MidD7P73

lemma MidD7P75 : Rows midTest 7 1073741824 1 1 30 35 :=
  Rows.join MidD7P31 MidD7P32

lemma MidD7P76 : Rows midTest 7 1073741824 1 1 28 35 :=
  Rows.join MidD7P30 MidD7P75

lemma MidD7P77 : Rows midTest 7 1073741824 1 1 22 35 :=
  Rows.join MidD7P74 MidD7P76

lemma MidD7P78 : Rows midTest 7 1073741824 1 1 13 35 :=
  Rows.join MidD7P72 MidD7P77

lemma MidD7P79 : Rows midTest 7 1073741824 1 1 1 35 :=
  Rows.join MidD7P67 MidD7P78

lemma MidD7P80 : Rows midTest 7 1073741824 1 1 38 44 :=
  Rows.join MidD7P34 MidD7P35

lemma MidD7P81 : Rows midTest 7 1073741824 1 1 35 44 :=
  Rows.join MidD7P33 MidD7P80

lemma MidD7P82 : Rows midTest 7 1073741824 1 1 47 55 :=
  Rows.join MidD7P37 MidD7P38

lemma MidD7P83 : Rows midTest 7 1073741824 1 1 44 55 :=
  Rows.join MidD7P36 MidD7P82

lemma MidD7P84 : Rows midTest 7 1073741824 1 1 35 55 :=
  Rows.join MidD7P81 MidD7P83

lemma MidD7P85 : Rows midTest 7 1073741824 1 1 59 69 :=
  Rows.join MidD7P40 MidD7P41

lemma MidD7P86 : Rows midTest 7 1073741824 1 1 55 69 :=
  Rows.join MidD7P39 MidD7P85

lemma MidD7P87 : Rows midTest 7 1073741824 1 1 73 85 :=
  Rows.join MidD7P43 MidD7P44

lemma MidD7P88 : Rows midTest 7 1073741824 1 1 69 85 :=
  Rows.join MidD7P42 MidD7P87

lemma MidD7P89 : Rows midTest 7 1073741824 1 1 55 85 :=
  Rows.join MidD7P86 MidD7P88

lemma MidD7P90 : Rows midTest 7 1073741824 1 1 35 85 :=
  Rows.join MidD7P84 MidD7P89

lemma MidD7P91 : Rows midTest 7 1073741824 1 1 93 116 :=
  Rows.join MidD7P46 MidD7P47

lemma MidD7P92 : Rows midTest 7 1073741824 1 1 85 116 :=
  Rows.join MidD7P45 MidD7P91

lemma MidD7P93 : Rows midTest 7 1073741824 1 1 124 147 :=
  Rows.join MidD7P49 MidD7P50

lemma MidD7P94 : Rows midTest 7 1073741824 1 1 116 147 :=
  Rows.join MidD7P48 MidD7P93

lemma MidD7P95 : Rows midTest 7 1073741824 1 1 85 147 :=
  Rows.join MidD7P92 MidD7P94

lemma MidD7P96 : Rows midTest 7 1073741824 1 1 163 213 :=
  Rows.join MidD7P52 MidD7P53

lemma MidD7P97 : Rows midTest 7 1073741824 1 1 147 213 :=
  Rows.join MidD7P51 MidD7P96

lemma MidD7P98 : Rows midTest 7 1073741824 1 1 258 536 :=
  Rows.join MidD7P55 MidD7P56

lemma MidD7P99 : Rows midTest 7 1073741824 1 1 213 536 :=
  Rows.join MidD7P54 MidD7P98

lemma MidD7P100 : Rows midTest 7 1073741824 1 1 147 536 :=
  Rows.join MidD7P97 MidD7P99

lemma MidD7P101 : Rows midTest 7 1073741824 1 1 85 536 :=
  Rows.join MidD7P95 MidD7P100

lemma MidD7P102 : Rows midTest 7 1073741824 1 1 35 536 :=
  Rows.join MidD7P90 MidD7P101

lemma MidD7P103 : Rows midTest 7 1073741824 1 1 1 536 :=
  Rows.join MidD7P79 MidD7P102

lemma MidD7 : Sweep midTest 7 1073741824 1 1 :=
  swept MidD7P103 (by decide +kernel)

lemma MidD10P2 : Rows midTest 10 1073741824 1 1 1 2 :=
  row_ok (n:=10368) MidD10P1 (by decide +kernel)

lemma MidD10P4 : Rows midTest 10 1073741824 1 1 2 3 :=
  row_ok (n:=3712) MidD10P3 (by decide +kernel)

lemma MidD10P6 : Rows midTest 10 1073741824 1 1 3 4 :=
  row_ok (n:=2048) MidD10P5 (by decide +kernel)

lemma MidD10P8 : Rows midTest 10 1073741824 1 1 4 5 :=
  row_ok (n:=1344) MidD10P7 (by decide +kernel)

lemma MidD10P10 : Rows midTest 10 1073741824 1 1 5 6 :=
  row_ok (n:=960) MidD10P9 (by decide +kernel)

lemma MidD10P12 : Rows midTest 10 1073741824 1 1 6 7 :=
  row_ok (n:=768) MidD10P11 (by decide +kernel)

lemma MidD10P14 : Rows midTest 10 1073741824 1 1 7 8 :=
  row_ok (n:=576) MidD10P13 (by decide +kernel)

lemma MidD10P54 : Rows midTest 10 1073741824 1 1 1 3 :=
  Rows.join MidD10P2 MidD10P4

lemma MidD10P55 : Rows midTest 10 1073741824 1 1 4 6 :=
  Rows.join MidD10P8 MidD10P10

lemma MidD10P56 : Rows midTest 10 1073741824 1 1 3 6 :=
  Rows.join MidD10P6 MidD10P55

lemma MidD10P57 : Rows midTest 10 1073741824 1 1 1 6 :=
  Rows.join MidD10P54 MidD10P56

lemma MidD10P58 : Rows midTest 10 1073741824 1 1 7 9 :=
  Rows.join MidD10P14 MidD10P15

lemma MidD10P59 : Rows midTest 10 1073741824 1 1 6 9 :=
  Rows.join MidD10P12 MidD10P58

lemma MidD10P60 : Rows midTest 10 1073741824 1 1 10 12 :=
  Rows.join MidD10P17 MidD10P18

lemma MidD10P61 : Rows midTest 10 1073741824 1 1 9 12 :=
  Rows.join MidD10P16 MidD10P60

lemma MidD10P62 : Rows midTest 10 1073741824 1 1 6 12 :=
  Rows.join MidD10P59 MidD10P61

lemma MidD10P63 : Rows midTest 10 1073741824 1 1 1 12 :=
  Rows.join MidD10P57 MidD10P62

lemma MidD10P64 : Rows midTest 10 1073741824 1 1 13 15 :=
  Rows.join MidD10P20 MidD10P21

lemma MidD10P65 : Rows midTest 10 1073741824 1 1 12 15 :=
  Rows.join MidD10P19 MidD10P64

lemma MidD10P66 : Rows midTest 10 1073741824 1 1 16 20 :=
  Rows.join MidD10P23 MidD10P24

lemma MidD10P67 : Rows midTest 10 1073741824 1 1 15 20 :=
  Rows.join MidD10P22 MidD10P66

lemma MidD10P68 : Rows midTest 10 1073741824 1 1 12 20 :=
  Rows.join MidD10P65 MidD10P67

lemma MidD10P69 : Rows midTest 10 1073741824 1 1 22 26 :=
  Rows.join MidD10P26 MidD10P27

lemma MidD10P70 : Rows midTest 10 1073741824 1 1 20 26 :=
  Rows.join MidD10P25 MidD10P69

lemma MidD10P71 : Rows midTest 10 1073741824 1 1 28 33 :=
  Rows.join MidD10P29 MidD10P30

lemma MidD10P72 : Rows midTest 10 1073741824 1 1 26 33 :=
  Rows.join MidD10P28 MidD10P71

lemma MidD10P73 : Rows midTest 10 1073741824 1 1 20 33 :=
  Rows.join MidD10P70 MidD10P72

lemma MidD10P74 : Rows midTest 10 1073741824 1 1 12 33 :=
  Rows.join MidD10P68 MidD10P73

lemma MidD10P75 : Rows midTest 10 1073741824 1 1 1 33 :=
  Rows.join MidD10P63 MidD10P74

lemma MidD10P76 : Rows midTest 10 1073741824 1 1 33 39 :=
  Rows.join MidD10P31 MidD10P32

lemma MidD10P77 : Rows midTest 10 1073741824 1 1 42 49 :=
  Rows.join MidD10P34 MidD10P35

lemma MidD10P78 : Rows midTest 10 1073741824 1 1 39 49 :=
  Rows.join MidD10P33 MidD10P77

lemma MidD10P79 : Rows midTest 10 1073741824 1 1 33 49 :=
  Rows.join MidD10P76 MidD10P78

lemma MidD10P80 : Rows midTest 10 1073741824 1 1 52 61 :=
  Rows.join MidD10P37 MidD10P38

lemma MidD10P81 : Rows midTest 10 1073741824 1 1 49 61 :=
  Rows.join MidD10P36 MidD10P80

lemma MidD10P82 : Rows midTest 10 1073741824 1 1 65 75 :=
  Rows.join MidD10P40 MidD10P41

lemma MidD10P83 : Rows midTest 10 1073741824 1 1 61 75 :=
  Rows.join MidD10P39 MidD10P82

lemma MidD10P84 : Rows midTest 10 1073741824 1 1 49 75 :=
  Rows.join MidD10P81 MidD10P83

lemma MidD10P85 : Rows midTest 10 1073741824 1 1 33 75 :=
  Rows.join MidD10P79 MidD10P84

lemma MidD10P86 : Rows midTest 10 1073741824 1 1 82 103 :=
  Rows.join MidD10P43 MidD10P44

lemma MidD10P87 : Rows midTest 10 1073741824 1 1 75 103 :=
  Rows.join MidD10P42 MidD10P86

lemma MidD10P88 : Rows midTest 10 1073741824 1 1 110 130 :=
  Rows.join MidD10P46 MidD10P47

lemma MidD10P89 : Rows midTest 10 1073741824 1 1 103 130 :=
  Rows.join MidD10P45 MidD10P88

lemma MidD10P90 : Rows midTest 10 1073741824 1 1 75 130 :=
  Rows.join MidD10P87 MidD10P89

lemma MidD10P91 : Rows midTest 10 1073741824 1 1 144 189 :=
  Rows.join MidD10P49 MidD10P50

lemma MidD10P92 : Rows midTest 10 1073741824 1 1 130 189 :=
  Rows.join MidD10P48 MidD10P91

lemma MidD10P93 : Rows midTest 10 1073741824 1 1 229 476 :=
  Rows.join MidD10P52 MidD10P53

lemma MidD10P94 : Rows midTest 10 1073741824 1 1 189 476 :=
  Rows.join MidD10P51 MidD10P93

lemma MidD10P95 : Rows midTest 10 1073741824 1 1 130 476 :=
  Rows.join MidD10P92 MidD10P94

lemma MidD10P96 : Rows midTest 10 1073741824 1 1 75 476 :=
  Rows.join MidD10P90 MidD10P95

lemma MidD10P97 : Rows midTest 10 1073741824 1 1 33 476 :=
  Rows.join MidD10P85 MidD10P96

lemma MidD10P98 : Rows midTest 10 1073741824 1 1 1 476 :=
  Rows.join MidD10P75 MidD10P97

lemma MidD10 : Sweep midTest 10 1073741824 1 1 :=
  swept MidD10P98 (by decide +kernel)

lemma MidD11P2 : Rows midTest 11 1073741824 1 1 1 2 :=
  row_ok (n:=9920) MidD11P1 (by decide +kernel)

lemma MidD11P4 : Rows midTest 11 1073741824 1 1 2 3 :=
  row_ok (n:=3520) MidD11P3 (by decide +kernel)

lemma MidD11P6 : Rows midTest 11 1073741824 1 1 3 4 :=
  row_ok (n:=1920) MidD11P5 (by decide +kernel)

lemma MidD11P8 : Rows midTest 11 1073741824 1 1 4 5 :=
  row_ok (n:=1280) MidD11P7 (by decide +kernel)

lemma MidD11P10 : Rows midTest 11 1073741824 1 1 5 6 :=
  row_ok (n:=896) MidD11P9 (by decide +kernel)

lemma MidD11P12 : Rows midTest 11 1073741824 1 1 6 7 :=
  row_ok (n:=704) MidD11P11 (by decide +kernel)

lemma MidD11P14 : Rows midTest 11 1073741824 1 1 7 8 :=
  row_ok (n:=576) MidD11P13 (by decide +kernel)

lemma MidD11P53 : Rows midTest 11 1073741824 1 1 1 3 :=
  Rows.join MidD11P2 MidD11P4

lemma MidD11P54 : Rows midTest 11 1073741824 1 1 4 6 :=
  Rows.join MidD11P8 MidD11P10

lemma MidD11P55 : Rows midTest 11 1073741824 1 1 3 6 :=
  Rows.join MidD11P6 MidD11P54

lemma MidD11P56 : Rows midTest 11 1073741824 1 1 1 6 :=
  Rows.join MidD11P53 MidD11P55

lemma MidD11P57 : Rows midTest 11 1073741824 1 1 7 9 :=
  Rows.join MidD11P14 MidD11P15

lemma MidD11P58 : Rows midTest 11 1073741824 1 1 6 9 :=
  Rows.join MidD11P12 MidD11P57

lemma MidD11P59 : Rows midTest 11 1073741824 1 1 10 12 :=
  Rows.join MidD11P17 MidD11P18

lemma MidD11P60 : Rows midTest 11 1073741824 1 1 9 12 :=
  Rows.join MidD11P16 MidD11P59

lemma MidD11P61 : Rows midTest 11 1073741824 1 1 6 12 :=
  Rows.join MidD11P58 MidD11P60

lemma MidD11P62 : Rows midTest 11 1073741824 1 1 1 12 :=
  Rows.join MidD11P56 MidD11P61

lemma MidD11P63 : Rows midTest 11 1073741824 1 1 12 14 :=
  Rows.join MidD11P19 MidD11P20

lemma MidD11P64 : Rows midTest 11 1073741824 1 1 15 18 :=
  Rows.join MidD11P22 MidD11P23

lemma MidD11P65 : Rows midTest 11 1073741824 1 1 14 18 :=
  Rows.join MidD11P21 MidD11P64

lemma MidD11P66 : Rows midTest 11 1073741824 1 1 12 18 :=
  Rows.join MidD11P63 MidD11P65

lemma MidD11P67 : Rows midTest 11 1073741824 1 1 20 24 :=
  Rows.join MidD11P25 MidD11P26

lemma MidD11P68 : Rows midTest 11 1073741824 1 1 18 24 :=
  Rows.join MidD11P24 MidD11P67

lemma MidD11P69 : Rows midTest 11 1073741824 1 1 26 31 :=
  Rows.join MidD11P28 MidD11P29

lemma MidD11P70 : Rows midTest 11 1073741824 1 1 24 31 :=
  Rows.join MidD11P27 MidD11P69

lemma MidD11P71 : Rows midTest 11 1073741824 1 1 18 31 :=
  Rows.join MidD11P68 MidD11P70

lemma MidD11P72 : Rows midTest 11 1073741824 1 1 12 31 :=
  Rows.join MidD11P66 MidD11P71

lemma MidD11P73 : Rows midTest 11 1073741824 1 1 1 31 :=
  Rows.join MidD11P62 MidD11P72

lemma MidD11P74 : Rows midTest 11 1073741824 1 1 31 37 :=
  Rows.join MidD11P30 MidD11P31

lemma MidD11P75 : Rows midTest 11 1073741824 1 1 40 46 :=
  Rows.join MidD11P33 MidD11P34

lemma MidD11P76 : Rows midTest 11 1073741824 1 1 37 46 :=
  Rows.join MidD11P32 MidD11P75

lemma MidD11P77 : Rows midTest 11 1073741824 1 1 31 46 :=
  Rows.join MidD11P74 MidD11P76

lemma MidD11P78 : Rows midTest 11 1073741824 1 1 49 57 :=
  Rows.join MidD11P36 MidD11P37

lemma MidD11P79 : Rows midTest 11 1073741824 1 1 46 57 :=
  Rows.join MidD11P35 MidD11P78

lemma MidD11P80 : Rows midTest 11 1073741824 1 1 63 73 :=
  Rows.join MidD11P39 MidD11P40

lemma MidD11P81 : Rows midTest 11 1073741824 1 1 57 73 :=
  Rows.join MidD11P38 MidD11P80

lemma MidD11P82 : Rows midTest 11 1073741824 1 1 46 73 :=
  Rows.join MidD11P79 MidD11P81

lemma MidD11P83 : Rows midTest 11 1073741824 1 1 31 73 :=
  Rows.join MidD11P77 MidD11P82

lemma MidD11P84 : Rows midTest 11 1073741824 1 1 80 100 :=
  Rows.join MidD11P42 MidD11P43

lemma MidD11P85 : Rows midTest 11 1073741824 1 1 73 100 :=
  Rows.join MidD11P41 MidD11P84

lemma MidD11P86 : Rows midTest 11 1073741824 1 1 107 126 :=
  Rows.join MidD11P45 MidD11P46

lemma MidD11P87 : Rows midTest 11 1073741824 1 1 100 126 :=
  Rows.join MidD11P44 MidD11P86

lemma MidD11P88 : Rows midTest 11 1073741824 1 1 73 126 :=
  Rows.join MidD11P85 MidD11P87

lemma MidD11P89 : Rows midTest 11 1073741824 1 1 140 183 :=
  Rows.join MidD11P48 MidD11P49

lemma MidD11P90 : Rows midTest 11 1073741824 1 1 126 183 :=
  Rows.join MidD11P47 MidD11P89

lemma MidD11P91 : Rows midTest 11 1073741824 1 1 222 461 :=
  Rows.join MidD11P51 MidD11P52

lemma MidD11P92 : Rows midTest 11 1073741824 1 1 183 461 :=
  Rows.join MidD11P50 MidD11P91

lemma MidD11P93 : Rows midTest 11 1073741824 1 1 126 461 :=
  Rows.join MidD11P90 MidD11P92

lemma MidD11P94 : Rows midTest 11 1073741824 1 1 73 461 :=
  Rows.join MidD11P88 MidD11P93

lemma MidD11P95 : Rows midTest 11 1073741824 1 1 31 461 :=
  Rows.join MidD11P83 MidD11P94

lemma MidD11P96 : Rows midTest 11 1073741824 1 1 1 461 :=
  Rows.join MidD11P73 MidD11P95

lemma MidD11 : Sweep midTest 11 1073741824 1 1 :=
  swept MidD11P96 (by decide +kernel)

lemma MidD13P2 : Rows midTest 13 1073741824 1 1 1 2 :=
  row_ok (n:=9088) MidD13P1 (by decide +kernel)

lemma MidD13P4 : Rows midTest 13 1073741824 1 1 2 3 :=
  row_ok (n:=3264) MidD13P3 (by decide +kernel)

lemma MidD13P6 : Rows midTest 13 1073741824 1 1 3 4 :=
  row_ok (n:=1792) MidD13P5 (by decide +kernel)

lemma MidD13P8 : Rows midTest 13 1073741824 1 1 4 5 :=
  row_ok (n:=1152) MidD13P7 (by decide +kernel)

lemma MidD13P10 : Rows midTest 13 1073741824 1 1 5 6 :=
  row_ok (n:=832) MidD13P9 (by decide +kernel)

lemma MidD13P12 : Rows midTest 13 1073741824 1 1 6 7 :=
  row_ok (n:=640) MidD13P11 (by decide +kernel)

lemma MidD13P52 : Rows midTest 13 1073741824 1 1 1 3 :=
  Rows.join MidD13P2 MidD13P4

lemma MidD13P53 : Rows midTest 13 1073741824 1 1 4 6 :=
  Rows.join MidD13P8 MidD13P10

lemma MidD13P54 : Rows midTest 13 1073741824 1 1 3 6 :=
  Rows.join MidD13P6 MidD13P53

lemma MidD13P55 : Rows midTest 13 1073741824 1 1 1 6 :=
  Rows.join MidD13P52 MidD13P54

lemma MidD13P56 : Rows midTest 13 1073741824 1 1 7 9 :=
  Rows.join MidD13P13 MidD13P14

lemma MidD13P57 : Rows midTest 13 1073741824 1 1 6 9 :=
  Rows.join MidD13P12 MidD13P56

lemma MidD13P58 : Rows midTest 13 1073741824 1 1 10 12 :=
  Rows.join MidD13P16 MidD13P17

lemma MidD13P59 : Rows midTest 13 1073741824 1 1 9 12 :=
  Rows.join MidD13P15 MidD13P58

lemma MidD13P60 : Rows midTest 13 1073741824 1 1 6 12 :=
  Rows.join MidD13P57 MidD13P59

lemma MidD13P61 : Rows midTest 13 1073741824 1 1 1 12 :=
  Rows.join MidD13P55 MidD13P60

lemma MidD13P62 : Rows midTest 13 1073741824 1 1 12 14 :=
  Rows.join MidD13P18 MidD13P19

lemma MidD13P63 : Rows midTest 13 1073741824 1 1 15 19 :=
  Rows.join MidD13P21 MidD13P22

lemma MidD13P64 : Rows midTest 13 1073741824 1 1 14 19 :=
  Rows.join MidD13P20 MidD13P63

lemma MidD13P65 : Rows midTest 13 1073741824 1 1 12 19 :=
  Rows.join MidD13P62 MidD13P64

lemma MidD13P66 : Rows midTest 13 1073741824 1 1 21 25 :=
  Rows.join MidD13P24 MidD13P25

lemma MidD13P67 : Rows midTest 13 1073741824 1 1 19 25 :=
  Rows.join MidD13P23 MidD13P66

lemma MidD13P68 : Rows midTest 13 1073741824 1 1 27 31 :=
  Rows.join MidD13P27 MidD13P28

lemma MidD13P69 : Rows midTest 13 1073741824 1 1 25 31 :=
  Rows.join MidD13P26 MidD13P68

lemma MidD13P70 : Rows midTest 13 1073741824 1 1 19 31 :=
  Rows.join MidD13P67 MidD13P69

lemma MidD13P71 : Rows midTest 13 1073741824 1 1 12 31 :=
  Rows.join MidD13P65 MidD13P70

lemma MidD13P72 : Rows midTest 13 1073741824 1 1 1 31 :=
  Rows.join MidD13P61 MidD13P71

lemma MidD13P73 : Rows midTest 13 1073741824 1 1 31 36 :=
  Rows.join MidD13P29 MidD13P30

lemma MidD13P74 : Rows midTest 13 1073741824 1 1 38 45 :=
  Rows.join MidD13P32 MidD13P33

lemma MidD13P75 : Rows midTest 13 1073741824 1 1 36 45 :=
  Rows.join MidD13P31 MidD13P74

lemma MidD13P76 : Rows midTest 13 1073741824 1 1 31 45 :=
  Rows.join MidD13P73 MidD13P75

lemma MidD13P77 : Rows midTest 13 1073741824 1 1 48 56 :=
  Rows.join MidD13P35 MidD13P36

lemma MidD13P78 : Rows midTest 13 1073741824 1 1 45 56 :=
  Rows.join MidD13P34 MidD13P77

lemma MidD13P79 : Rows midTest 13 1073741824 1 1 60 69 :=
  Rows.join MidD13P38 MidD13P39

lemma MidD13P80 : Rows midTest 13 1073741824 1 1 56 69 :=
  Rows.join MidD13P37 MidD13P79

lemma MidD13P81 : Rows midTest 13 1073741824 1 1 45 69 :=
  Rows.join MidD13P78 MidD13P80

lemma MidD13P82 : Rows midTest 13 1073741824 1 1 31 69 :=
  Rows.join MidD13P76 MidD13P81

lemma MidD13P83 : Rows midTest 13 1073741824 1 1 75 94 :=
  Rows.join MidD13P41 MidD13P42

lemma MidD13P84 : Rows midTest 13 1073741824 1 1 69 94 :=
  Rows.join MidD13P40 MidD13P83

lemma MidD13P85 : Rows midTest 13 1073741824 1 1 101 120 :=
  Rows.join MidD13P44 MidD13P45

lemma MidD13P86 : Rows midTest 13 1073741824 1 1 94 120 :=
  Rows.join MidD13P43 MidD13P85

lemma MidD13P87 : Rows midTest 13 1073741824 1 1 69 120 :=
  Rows.join MidD13P84 MidD13P86

lemma MidD13P88 : Rows midTest 13 1073741824 1 1 132 173 :=
  Rows.join MidD13P47 MidD13P48

lemma MidD13P89 : Rows midTest 13 1073741824 1 1 120 173 :=
  Rows.join MidD13P46 MidD13P88

lemma MidD13P90 : Rows midTest 13 1073741824 1 1 210 436 :=
  Rows.join MidD13P50 MidD13P51

lemma MidD13P91 : Rows midTest 13 1073741824 1 1 173 436 :=
  Rows.join MidD13P49 MidD13P90

lemma MidD13P92 : Rows midTest 13 1073741824 1 1 120 436 :=
  Rows.join MidD13P89 MidD13P91

lemma MidD13P93 : Rows midTest 13 1073741824 1 1 69 436 :=
  Rows.join MidD13P87 MidD13P92

lemma MidD13P94 : Rows midTest 13 1073741824 1 1 31 436 :=
  Rows.join MidD13P82 MidD13P93

lemma MidD13P95 : Rows midTest 13 1073741824 1 1 1 436 :=
  Rows.join MidD13P72 MidD13P94

lemma MidD13 : Sweep midTest 13 1073741824 1 1 :=
  swept MidD13P95 (by decide +kernel)

lemma MidD14P2 : Rows midTest 14 1073741824 1 1 1 2 :=
  row_ok (n:=8768) MidD14P1 (by decide +kernel)

lemma MidD14P4 : Rows midTest 14 1073741824 1 1 2 3 :=
  row_ok (n:=3136) MidD14P3 (by decide +kernel)

lemma MidD14P6 : Rows midTest 14 1073741824 1 1 3 4 :=
  row_ok (n:=1728) MidD14P5 (by decide +kernel)

lemma MidD14P8 : Rows midTest 14 1073741824 1 1 4 5 :=
  row_ok (n:=1152) MidD14P7 (by decide +kernel)

lemma MidD14P10 : Rows midTest 14 1073741824 1 1 5 6 :=
  row_ok (n:=832) MidD14P9 (by decide +kernel)

lemma MidD14P12 : Rows midTest 14 1073741824 1 1 6 7 :=
  row_ok (n:=640) MidD14P11 (by decide +kernel)

lemma MidD14P52 : Rows midTest 14 1073741824 1 1 1 3 :=
  Rows.join MidD14P2 MidD14P4

lemma MidD14P53 : Rows midTest 14 1073741824 1 1 4 6 :=
  Rows.join MidD14P8 MidD14P10

lemma MidD14P54 : Rows midTest 14 1073741824 1 1 3 6 :=
  Rows.join MidD14P6 MidD14P53

lemma MidD14P55 : Rows midTest 14 1073741824 1 1 1 6 :=
  Rows.join MidD14P52 MidD14P54

lemma MidD14P56 : Rows midTest 14 1073741824 1 1 7 9 :=
  Rows.join MidD14P13 MidD14P14

lemma MidD14P57 : Rows midTest 14 1073741824 1 1 6 9 :=
  Rows.join MidD14P12 MidD14P56

lemma MidD14P58 : Rows midTest 14 1073741824 1 1 10 12 :=
  Rows.join MidD14P16 MidD14P17

lemma MidD14P59 : Rows midTest 14 1073741824 1 1 9 12 :=
  Rows.join MidD14P15 MidD14P58

lemma MidD14P60 : Rows midTest 14 1073741824 1 1 6 12 :=
  Rows.join MidD14P57 MidD14P59

lemma MidD14P61 : Rows midTest 14 1073741824 1 1 1 12 :=
  Rows.join MidD14P55 MidD14P60

lemma MidD14P62 : Rows midTest 14 1073741824 1 1 12 14 :=
  Rows.join MidD14P18 MidD14P19

lemma MidD14P63 : Rows midTest 14 1073741824 1 1 15 18 :=
  Rows.join MidD14P21 MidD14P22

lemma MidD14P64 : Rows midTest 14 1073741824 1 1 14 18 :=
  Rows.join MidD14P20 MidD14P63

lemma MidD14P65 : Rows midTest 14 1073741824 1 1 12 18 :=
  Rows.join MidD14P62 MidD14P64

lemma MidD14P66 : Rows midTest 14 1073741824 1 1 20 24 :=
  Rows.join MidD14P24 MidD14P25

lemma MidD14P67 : Rows midTest 14 1073741824 1 1 18 24 :=
  Rows.join MidD14P23 MidD14P66

lemma MidD14P68 : Rows midTest 14 1073741824 1 1 26 30 :=
  Rows.join MidD14P27 MidD14P28

lemma MidD14P69 : Rows midTest 14 1073741824 1 1 24 30 :=
  Rows.join MidD14P26 MidD14P68

lemma MidD14P70 : Rows midTest 14 1073741824 1 1 18 30 :=
  Rows.join MidD14P67 MidD14P69

lemma MidD14P71 : Rows midTest 14 1073741824 1 1 12 30 :=
  Rows.join MidD14P65 MidD14P70

lemma MidD14P72 : Rows midTest 14 1073741824 1 1 1 30 :=
  Rows.join MidD14P61 MidD14P71

lemma MidD14P73 : Rows midTest 14 1073741824 1 1 30 35 :=
  Rows.join MidD14P29 MidD14P30

lemma MidD14P74 : Rows midTest 14 1073741824 1 1 37 44 :=
  Rows.join MidD14P32 MidD14P33

lemma MidD14P75 : Rows midTest 14 1073741824 1 1 35 44 :=
  Rows.join MidD14P31 MidD14P74

lemma MidD14P76 : Rows midTest 14 1073741824 1 1 30 44 :=
  Rows.join MidD14P73 MidD14P75

lemma MidD14P77 : Rows midTest 14 1073741824 1 1 47 55 :=
  Rows.join MidD14P35 MidD14P36

lemma MidD14P78 : Rows midTest 14 1073741824 1 1 44 55 :=
  Rows.join MidD14P34 MidD14P77

lemma MidD14P79 : Rows midTest 14 1073741824 1 1 58 67 :=
  Rows.join MidD14P38 MidD14P39

lemma MidD14P80 : Rows midTest 14 1073741824 1 1 55 67 :=
  Rows.join MidD14P37 MidD14P79

lemma MidD14P81 : Rows midTest 14 1073741824 1 1 44 67 :=
  Rows.join MidD14P78 MidD14P80

lemma MidD14P82 : Rows midTest 14 1073741824 1 1 30 67 :=
  Rows.join MidD14P76 MidD14P81

lemma MidD14P83 : Rows midTest 14 1073741824 1 1 74 92 :=
  Rows.join MidD14P41 MidD14P42

lemma MidD14P84 : Rows midTest 14 1073741824 1 1 67 92 :=
  Rows.join MidD14P40 MidD14P83

lemma MidD14P85 : Rows midTest 14 1073741824 1 1 99 117 :=
  Rows.join MidD14P44 MidD14P45

lemma MidD14P86 : Rows midTest 14 1073741824 1 1 92 117 :=
  Rows.join MidD14P43 MidD14P85

lemma MidD14P87 : Rows midTest 14 1073741824 1 1 67 117 :=
  Rows.join MidD14P84 MidD14P86

lemma MidD14P88 : Rows midTest 14 1073741824 1 1 129 169 :=
  Rows.join MidD14P47 MidD14P48

lemma MidD14P89 : Rows midTest 14 1073741824 1 1 117 169 :=
  Rows.join MidD14P46 MidD14P88

lemma MidD14P90 : Rows midTest 14 1073741824 1 1 205 425 :=
  Rows.join MidD14P50 MidD14P51

lemma MidD14P91 : Rows midTest 14 1073741824 1 1 169 425 :=
  Rows.join MidD14P49 MidD14P90

lemma MidD14P92 : Rows midTest 14 1073741824 1 1 117 425 :=
  Rows.join MidD14P89 MidD14P91

lemma MidD14P93 : Rows midTest 14 1073741824 1 1 67 425 :=
  Rows.join MidD14P87 MidD14P92

lemma MidD14P94 : Rows midTest 14 1073741824 1 1 30 425 :=
  Rows.join MidD14P82 MidD14P93

lemma MidD14P95 : Rows midTest 14 1073741824 1 1 1 425 :=
  Rows.join MidD14P72 MidD14P94

lemma MidD14 : Sweep midTest 14 1073741824 1 1 :=
  swept MidD14P95 (by decide +kernel)

lemma MidD15P2 : Rows midTest 15 1073741824 1 1 1 2 :=
  row_ok (n:=8512) MidD15P1 (by decide +kernel)

lemma MidD15P4 : Rows midTest 15 1073741824 1 1 2 3 :=
  row_ok (n:=3008) MidD15P3 (by decide +kernel)

lemma MidD15P6 : Rows midTest 15 1073741824 1 1 3 4 :=
  row_ok (n:=1664) MidD15P5 (by decide +kernel)

lemma MidD15P8 : Rows midTest 15 1073741824 1 1 4 5 :=
  row_ok (n:=1088) MidD15P7 (by decide +kernel)

lemma MidD15P10 : Rows midTest 15 1073741824 1 1 5 6 :=
  row_ok (n:=768) MidD15P9 (by decide +kernel)

lemma MidD15P12 : Rows midTest 15 1073741824 1 1 6 7 :=
  row_ok (n:=576) MidD15P11 (by decide +kernel)

lemma MidD15P51 : Rows midTest 15 1073741824 1 1 1 3 :=
  Rows.join MidD15P2 MidD15P4

lemma MidD15P52 : Rows midTest 15 1073741824 1 1 4 6 :=
  Rows.join MidD15P8 MidD15P10

lemma MidD15P53 : Rows midTest 15 1073741824 1 1 3 6 :=
  Rows.join MidD15P6 MidD15P52

lemma MidD15P54 : Rows midTest 15 1073741824 1 1 1 6 :=
  Rows.join MidD15P51 MidD15P53

lemma MidD15P55 : Rows midTest 15 1073741824 1 1 7 9 :=
  Rows.join MidD15P13 MidD15P14

lemma MidD15P56 : Rows midTest 15 1073741824 1 1 6 9 :=
  Rows.join MidD15P12 MidD15P55

lemma MidD15P57 : Rows midTest 15 1073741824 1 1 10 12 :=
  Rows.join MidD15P16 MidD15P17

lemma MidD15P58 : Rows midTest 15 1073741824 1 1 9 12 :=
  Rows.join MidD15P15 MidD15P57

lemma MidD15P59 : Rows midTest 15 1073741824 1 1 6 12 :=
  Rows.join MidD15P56 MidD15P58

lemma MidD15P60 : Rows midTest 15 1073741824 1 1 1 12 :=
  Rows.join MidD15P54 MidD15P59

lemma MidD15P61 : Rows midTest 15 1073741824 1 1 12 14 :=
  Rows.join MidD15P18 MidD15P19

lemma MidD15P62 : Rows midTest 15 1073741824 1 1 15 19 :=
  Rows.join MidD15P21 MidD15P22

lemma MidD15P63 : Rows midTest 15 1073741824 1 1 14 19 :=
  Rows.join MidD15P20 MidD15P62

lemma MidD15P64 : Rows midTest 15 1073741824 1 1 12 19 :=
  Rows.join MidD15P61 MidD15P63

lemma MidD15P65 : Rows midTest 15 1073741824 1 1 21 25 :=
  Rows.join MidD15P24 MidD15P25

lemma MidD15P66 : Rows midTest 15 1073741824 1 1 19 25 :=
  Rows.join MidD15P23 MidD15P65

lemma MidD15P67 : Rows midTest 15 1073741824 1 1 27 31 :=
  Rows.join MidD15P27 MidD15P28

lemma MidD15P68 : Rows midTest 15 1073741824 1 1 25 31 :=
  Rows.join MidD15P26 MidD15P67

lemma MidD15P69 : Rows midTest 15 1073741824 1 1 19 31 :=
  Rows.join MidD15P66 MidD15P68

lemma MidD15P70 : Rows midTest 15 1073741824 1 1 12 31 :=
  Rows.join MidD15P64 MidD15P69

lemma MidD15P71 : Rows midTest 15 1073741824 1 1 1 31 :=
  Rows.join MidD15P60 MidD15P70

lemma MidD15P72 : Rows midTest 15 1073741824 1 1 31 36 :=
  Rows.join MidD15P29 MidD15P30

lemma MidD15P73 : Rows midTest 15 1073741824 1 1 39 46 :=
  Rows.join MidD15P32 MidD15P33

lemma MidD15P74 : Rows midTest 15 1073741824 1 1 36 46 :=
  Rows.join MidD15P31 MidD15P73

lemma MidD15P75 : Rows midTest 15 1073741824 1 1 31 46 :=
  Rows.join MidD15P72 MidD15P74

lemma MidD15P76 : Rows midTest 15 1073741824 1 1 49 57 :=
  Rows.join MidD15P35 MidD15P36

lemma MidD15P77 : Rows midTest 15 1073741824 1 1 46 57 :=
  Rows.join MidD15P34 MidD15P76

lemma MidD15P78 : Rows midTest 15 1073741824 1 1 61 72 :=
  Rows.join MidD15P38 MidD15P39

lemma MidD15P79 : Rows midTest 15 1073741824 1 1 57 72 :=
  Rows.join MidD15P37 MidD15P78

lemma MidD15P80 : Rows midTest 15 1073741824 1 1 46 72 :=
  Rows.join MidD15P77 MidD15P79

lemma MidD15P81 : Rows midTest 15 1073741824 1 1 31 72 :=
  Rows.join MidD15P75 MidD15P80

lemma MidD15P82 : Rows midTest 15 1073741824 1 1 72 90 :=
  Rows.join MidD15P40 MidD15P41

lemma MidD15P83 : Rows midTest 15 1073741824 1 1 96 114 :=
  Rows.join MidD15P43 MidD15P44

lemma MidD15P84 : Rows midTest 15 1073741824 1 1 90 114 :=
  Rows.join MidD15P42 MidD15P83

lemma MidD15P85 : Rows midTest 15 1073741824 1 1 72 114 :=
  Rows.join MidD15P82 MidD15P84

lemma MidD15P86 : Rows midTest 15 1073741824 1 1 126 165 :=
  Rows.join MidD15P46 MidD15P47

lemma MidD15P87 : Rows midTest 15 1073741824 1 1 114 165 :=
  Rows.join MidD15P45 MidD15P86

lemma MidD15P88 : Rows midTest 15 1073741824 1 1 200 416 :=
  Rows.join MidD15P49 MidD15P50

lemma MidD15P89 : Rows midTest 15 1073741824 1 1 165 416 :=
  Rows.join MidD15P48 MidD15P88

lemma MidD15P90 : Rows midTest 15 1073741824 1 1 114 416 :=
  Rows.join MidD15P87 MidD15P89

lemma MidD15P91 : Rows midTest 15 1073741824 1 1 72 416 :=
  Rows.join MidD15P85 MidD15P90

lemma MidD15P92 : Rows midTest 15 1073741824 1 1 31 416 :=
  Rows.join MidD15P81 MidD15P91

lemma MidD15P93 : Rows midTest 15 1073741824 1 1 1 416 :=
  Rows.join MidD15P71 MidD15P92

lemma MidD15 : Sweep midTest 15 1073741824 1 1 :=
  swept MidD15P93 (by decide +kernel)

lemma MidD21P2 : Rows midTest 21 1073741824 1 1 1 2 :=
  row_ok (n:=7168) MidD21P1 (by decide +kernel)

lemma MidD21P4 : Rows midTest 21 1073741824 1 1 2 3 :=
  row_ok (n:=2560) MidD21P3 (by decide +kernel)

lemma MidD21P6 : Rows midTest 21 1073741824 1 1 3 4 :=
  row_ok (n:=1408) MidD21P5 (by decide +kernel)

lemma MidD21P8 : Rows midTest 21 1073741824 1 1 4 5 :=
  row_ok (n:=896) MidD21P7 (by decide +kernel)

lemma MidD21P10 : Rows midTest 21 1073741824 1 1 5 6 :=
  row_ok (n:=640) MidD21P9 (by decide +kernel)

lemma MidD21P49 : Rows midTest 21 1073741824 1 1 1 3 :=
  Rows.join MidD21P2 MidD21P4

lemma MidD21P50 : Rows midTest 21 1073741824 1 1 4 6 :=
  Rows.join MidD21P8 MidD21P10

lemma MidD21P51 : Rows midTest 21 1073741824 1 1 3 6 :=
  Rows.join MidD21P6 MidD21P50

lemma MidD21P52 : Rows midTest 21 1073741824 1 1 1 6 :=
  Rows.join MidD21P49 MidD21P51

lemma MidD21P53 : Rows midTest 21 1073741824 1 1 6 8 :=
  Rows.join MidD21P11 MidD21P12

lemma MidD21P54 : Rows midTest 21 1073741824 1 1 9 11 :=
  Rows.join MidD21P14 MidD21P15

lemma MidD21P55 : Rows midTest 21 1073741824 1 1 8 11 :=
  Rows.join MidD21P13 MidD21P54

lemma MidD21P56 : Rows midTest 21 1073741824 1 1 6 11 :=
  Rows.join MidD21P53 MidD21P55

lemma MidD21P57 : Rows midTest 21 1073741824 1 1 1 11 :=
  Rows.join MidD21P52 MidD21P56

lemma MidD21P58 : Rows midTest 21 1073741824 1 1 11 13 :=
  Rows.join MidD21P16 MidD21P17

lemma MidD21P59 : Rows midTest 21 1073741824 1 1 14 16 :=
  Rows.join MidD21P19 MidD21P20

lemma MidD21P60 : Rows midTest 21 1073741824 1 1 13 16 :=
  Rows.join MidD21P18 MidD21P59

lemma MidD21P61 : Rows midTest 21 1073741824 1 1 11 16 :=
  Rows.join MidD21P58 MidD21P60

lemma MidD21P62 : Rows midTest 21 1073741824 1 1 18 22 :=
  Rows.join MidD21P22 MidD21P23

lemma MidD21P63 : Rows midTest 21 1073741824 1 1 16 22 :=
  Rows.join MidD21P21 MidD21P62

lemma MidD21P64 : Rows midTest 21 1073741824 1 1 24 28 :=
  Rows.join MidD21P25 MidD21P26

lemma MidD21P65 : Rows midTest 21 1073741824 1 1 22 28 :=
  Rows.join MidD21P24 MidD21P64

lemma MidD21P66 : Rows midTest 21 1073741824 1 1 16 28 :=
  Rows.join MidD21P63 MidD21P65

lemma MidD21P67 : Rows midTest 21 1073741824 1 1 11 28 :=
  Rows.join MidD21P61 MidD21P66

lemma MidD21P68 : Rows midTest 21 1073741824 1 1 1 28 :=
  Rows.join MidD21P57 MidD21P67

lemma MidD21P69 : Rows midTest 21 1073741824 1 1 28 32 :=
  Rows.join MidD21P27 MidD21P28

lemma MidD21P70 : Rows midTest 21 1073741824 1 1 35 41 :=
  Rows.join MidD21P30 MidD21P31

lemma MidD21P71 : Rows midTest 21 1073741824 1 1 32 41 :=
  Rows.join MidD21P29 MidD21P70

lemma MidD21P72 : Rows midTest 21 1073741824 1 1 28 41 :=
  Rows.join MidD21P69 MidD21P71

lemma MidD21P73 : Rows midTest 21 1073741824 1 1 44 51 :=
  Rows.join MidD21P33 MidD21P34

lemma MidD21P74 : Rows midTest 21 1073741824 1 1 41 51 :=
  Rows.join MidD21P32 MidD21P73

lemma MidD21P75 : Rows midTest 21 1073741824 1 1 55 64 :=
  Rows.join MidD21P36 MidD21P37

lemma MidD21P76 : Rows midTest 21 1073741824 1 1 51 64 :=
  Rows.join MidD21P35 MidD21P75

lemma MidD21P77 : Rows midTest 21 1073741824 1 1 41 64 :=
  Rows.join MidD21P74 MidD21P76

lemma MidD21P78 : Rows midTest 21 1073741824 1 1 28 64 :=
  Rows.join MidD21P72 MidD21P77

lemma MidD21P79 : Rows midTest 21 1073741824 1 1 64 80 :=
  Rows.join MidD21P38 MidD21P39

lemma MidD21P80 : Rows midTest 21 1073741824 1 1 86 102 :=
  Rows.join MidD21P41 MidD21P42

lemma MidD21P81 : Rows midTest 21 1073741824 1 1 80 102 :=
  Rows.join MidD21P40 MidD21P80

lemma MidD21P82 : Rows midTest 21 1073741824 1 1 64 102 :=
  Rows.join MidD21P79 MidD21P81

lemma MidD21P83 : Rows midTest 21 1073741824 1 1 113 148 :=
  Rows.join MidD21P44 MidD21P45

lemma MidD21P84 : Rows midTest 21 1073741824 1 1 102 148 :=
  Rows.join MidD21P43 MidD21P83

lemma MidD21P85 : Rows midTest 21 1073741824 1 1 179 372 :=
  Rows.join MidD21P47 MidD21P48

lemma MidD21P86 : Rows midTest 21 1073741824 1 1 148 372 :=
  Rows.join MidD21P46 MidD21P85

lemma MidD21P87 : Rows midTest 21 1073741824 1 1 102 372 :=
  Rows.join MidD21P84 MidD21P86

lemma MidD21P88 : Rows midTest 21 1073741824 1 1 64 372 :=
  Rows.join MidD21P82 MidD21P87

lemma MidD21P89 : Rows midTest 21 1073741824 1 1 28 372 :=
  Rows.join MidD21P78 MidD21P88

lemma MidD21P90 : Rows midTest 21 1073741824 1 1 1 372 :=
  Rows.join MidD21P68 MidD21P89

lemma MidD21 : Sweep midTest 21 1073741824 1 1 :=
  swept MidD21P90 (by decide +kernel)

lemma MidD22P2 : Rows midTest 22 1073741824 1 1 1 2 :=
  row_ok (n:=7040) MidD22P1 (by decide +kernel)

lemma MidD22P4 : Rows midTest 22 1073741824 1 1 2 3 :=
  row_ok (n:=2496) MidD22P3 (by decide +kernel)

lemma MidD22P6 : Rows midTest 22 1073741824 1 1 3 4 :=
  row_ok (n:=1344) MidD22P5 (by decide +kernel)

lemma MidD22P8 : Rows midTest 22 1073741824 1 1 4 5 :=
  row_ok (n:=896) MidD22P7 (by decide +kernel)

lemma MidD22P10 : Rows midTest 22 1073741824 1 1 5 6 :=
  row_ok (n:=640) MidD22P9 (by decide +kernel)

lemma MidD22P49 : Rows midTest 22 1073741824 1 1 1 3 :=
  Rows.join MidD22P2 MidD22P4

lemma MidD22P50 : Rows midTest 22 1073741824 1 1 4 6 :=
  Rows.join MidD22P8 MidD22P10

lemma MidD22P51 : Rows midTest 22 1073741824 1 1 3 6 :=
  Rows.join MidD22P6 MidD22P50

lemma MidD22P52 : Rows midTest 22 1073741824 1 1 1 6 :=
  Rows.join MidD22P49 MidD22P51

lemma MidD22P53 : Rows midTest 22 1073741824 1 1 6 8 :=
  Rows.join MidD22P11 MidD22P12

lemma MidD22P54 : Rows midTest 22 1073741824 1 1 9 11 :=
  Rows.join MidD22P14 MidD22P15

lemma MidD22P55 : Rows midTest 22 1073741824 1 1 8 11 :=
  Rows.join MidD22P13 MidD22P54

lemma MidD22P56 : Rows midTest 22 1073741824 1 1 6 11 :=
  Rows.join MidD22P53 MidD22P55

lemma MidD22P57 : Rows midTest 22 1073741824 1 1 1 11 :=
  Rows.join MidD22P52 MidD22P56

lemma MidD22P58 : Rows midTest 22 1073741824 1 1 11 13 :=
  Rows.join MidD22P16 MidD22P17

lemma MidD22P59 : Rows midTest 22 1073741824 1 1 14 16 :=
  Rows.join MidD22P19 MidD22P20

lemma MidD22P60 : Rows midTest 22 1073741824 1 1 13 16 :=
  Rows.join MidD22P18 MidD22P59

lemma MidD22P61 : Rows midTest 22 1073741824 1 1 11 16 :=
  Rows.join MidD22P58 MidD22P60

lemma MidD22P62 : Rows midTest 22 1073741824 1 1 17 21 :=
  Rows.join MidD22P22 MidD22P23

lemma MidD22P63 : Rows midTest 22 1073741824 1 1 16 21 :=
  Rows.join MidD22P21 MidD22P62

lemma MidD22P64 : Rows midTest 22 1073741824 1 1 23 27 :=
  Rows.join MidD22P25 MidD22P26

lemma MidD22P65 : Rows midTest 22 1073741824 1 1 21 27 :=
  Rows.join MidD22P24 MidD22P64

lemma MidD22P66 : Rows midTest 22 1073741824 1 1 16 27 :=
  Rows.join MidD22P63 MidD22P65

lemma MidD22P67 : Rows midTest 22 1073741824 1 1 11 27 :=
  Rows.join MidD22P61 MidD22P66

lemma MidD22P68 : Rows midTest 22 1073741824 1 1 1 27 :=
  Rows.join MidD22P57 MidD22P67

lemma MidD22P69 : Rows midTest 22 1073741824 1 1 27 32 :=
  Rows.join MidD22P27 MidD22P28

lemma MidD22P70 : Rows midTest 22 1073741824 1 1 35 41 :=
  Rows.join MidD22P30 MidD22P31

lemma MidD22P71 : Rows midTest 22 1073741824 1 1 32 41 :=
  Rows.join MidD22P29 MidD22P70

lemma MidD22P72 : Rows midTest 22 1073741824 1 1 27 41 :=
  Rows.join MidD22P69 MidD22P71

lemma MidD22P73 : Rows midTest 22 1073741824 1 1 44 52 :=
  Rows.join MidD22P33 MidD22P34

lemma MidD22P74 : Rows midTest 22 1073741824 1 1 41 52 :=
  Rows.join MidD22P32 MidD22P73

lemma MidD22P75 : Rows midTest 22 1073741824 1 1 56 67 :=
  Rows.join MidD22P36 MidD22P37

lemma MidD22P76 : Rows midTest 22 1073741824 1 1 52 67 :=
  Rows.join MidD22P35 MidD22P75

lemma MidD22P77 : Rows midTest 22 1073741824 1 1 41 67 :=
  Rows.join MidD22P74 MidD22P76

lemma MidD22P78 : Rows midTest 22 1073741824 1 1 27 67 :=
  Rows.join MidD22P72 MidD22P77

lemma MidD22P79 : Rows midTest 22 1073741824 1 1 67 79 :=
  Rows.join MidD22P38 MidD22P39

lemma MidD22P80 : Rows midTest 22 1073741824 1 1 85 100 :=
  Rows.join MidD22P41 MidD22P42

lemma MidD22P81 : Rows midTest 22 1073741824 1 1 79 100 :=
  Rows.join MidD22P40 MidD22P80

lemma MidD22P82 : Rows midTest 22 1073741824 1 1 67 100 :=
  Rows.join MidD22P79 MidD22P81

lemma MidD22P83 : Rows midTest 22 1073741824 1 1 111 146 :=
  Rows.join MidD22P44 MidD22P45

lemma MidD22P84 : Rows midTest 22 1073741824 1 1 100 146 :=
  Rows.join MidD22P43 MidD22P83

lemma MidD22P85 : Rows midTest 22 1073741824 1 1 176 366 :=
  Rows.join MidD22P47 MidD22P48

lemma MidD22P86 : Rows midTest 22 1073741824 1 1 146 366 :=
  Rows.join MidD22P46 MidD22P85

lemma MidD22P87 : Rows midTest 22 1073741824 1 1 100 366 :=
  Rows.join MidD22P84 MidD22P86

lemma MidD22P88 : Rows midTest 22 1073741824 1 1 67 366 :=
  Rows.join MidD22P82 MidD22P87

lemma MidD22P89 : Rows midTest 22 1073741824 1 1 27 366 :=
  Rows.join MidD22P78 MidD22P88

lemma MidD22P90 : Rows midTest 22 1073741824 1 1 1 366 :=
  Rows.join MidD22P68 MidD22P89

lemma MidD22 : Sweep midTest 22 1073741824 1 1 :=
  swept MidD22P90 (by decide +kernel)

lemma MidD26P2 : Rows midTest 26 1073741824 1 1 1 2 :=
  row_ok (n:=6464) MidD26P1 (by decide +kernel)

lemma MidD26P4 : Rows midTest 26 1073741824 1 1 2 3 :=
  row_ok (n:=2304) MidD26P3 (by decide +kernel)

lemma MidD26P6 : Rows midTest 26 1073741824 1 1 3 4 :=
  row_ok (n:=1280) MidD26P5 (by decide +kernel)

lemma MidD26P8 : Rows midTest 26 1073741824 1 1 4 5 :=
  row_ok (n:=832) MidD26P7 (by decide +kernel)

lemma MidD26P10 : Rows midTest 26 1073741824 1 1 5 6 :=
  row_ok (n:=576) MidD26P9 (by decide +kernel)

lemma MidD26P47 : Rows midTest 26 1073741824 1 1 1 3 :=
  Rows.join MidD26P2 MidD26P4

lemma MidD26P48 : Rows midTest 26 1073741824 1 1 4 6 :=
  Rows.join MidD26P8 MidD26P10

lemma MidD26P49 : Rows midTest 26 1073741824 1 1 3 6 :=
  Rows.join MidD26P6 MidD26P48

lemma MidD26P50 : Rows midTest 26 1073741824 1 1 1 6 :=
  Rows.join MidD26P47 MidD26P49

lemma MidD26P51 : Rows midTest 26 1073741824 1 1 6 8 :=
  Rows.join MidD26P11 MidD26P12

lemma MidD26P52 : Rows midTest 26 1073741824 1 1 9 11 :=
  Rows.join MidD26P14 MidD26P15

lemma MidD26P53 : Rows midTest 26 1073741824 1 1 8 11 :=
  Rows.join MidD26P13 MidD26P52

lemma MidD26P54 : Rows midTest 26 1073741824 1 1 6 11 :=
  Rows.join MidD26P51 MidD26P53

lemma MidD26P55 : Rows midTest 26 1073741824 1 1 1 11 :=
  Rows.join MidD26P50 MidD26P54

lemma MidD26P56 : Rows midTest 26 1073741824 1 1 11 13 :=
  Rows.join MidD26P16 MidD26P17

lemma MidD26P57 : Rows midTest 26 1073741824 1 1 14 17 :=
  Rows.join MidD26P19 MidD26P20

lemma MidD26P58 : Rows midTest 26 1073741824 1 1 13 17 :=
  Rows.join MidD26P18 MidD26P57

lemma MidD26P59 : Rows midTest 26 1073741824 1 1 11 17 :=
  Rows.join MidD26P56 MidD26P58

lemma MidD26P60 : Rows midTest 26 1073741824 1 1 17 21 :=
  Rows.join MidD26P21 MidD26P22

lemma MidD26P61 : Rows midTest 26 1073741824 1 1 23 27 :=
  Rows.join MidD26P24 MidD26P25

lemma MidD26P62 : Rows midTest 26 1073741824 1 1 21 27 :=
  Rows.join MidD26P23 MidD26P61

lemma MidD26P63 : Rows midTest 26 1073741824 1 1 17 27 :=
  Rows.join MidD26P60 MidD26P62

lemma MidD26P64 : Rows midTest 26 1073741824 1 1 11 27 :=
  Rows.join MidD26P59 MidD26P63

lemma MidD26P65 : Rows midTest 26 1073741824 1 1 1 27 :=
  Rows.join MidD26P55 MidD26P64

lemma MidD26P66 : Rows midTest 26 1073741824 1 1 27 32 :=
  Rows.join MidD26P26 MidD26P27

lemma MidD26P67 : Rows midTest 26 1073741824 1 1 35 40 :=
  Rows.join MidD26P29 MidD26P30

lemma MidD26P68 : Rows midTest 26 1073741824 1 1 32 40 :=
  Rows.join MidD26P28 MidD26P67

lemma MidD26P69 : Rows midTest 26 1073741824 1 1 27 40 :=
  Rows.join MidD26P66 MidD26P68

lemma MidD26P70 : Rows midTest 26 1073741824 1 1 40 47 :=
  Rows.join MidD26P31 MidD26P32

lemma MidD26P71 : Rows midTest 26 1073741824 1 1 51 60 :=
  Rows.join MidD26P34 MidD26P35

lemma MidD26P72 : Rows midTest 26 1073741824 1 1 47 60 :=
  Rows.join MidD26P33 MidD26P71

lemma MidD26P73 : Rows midTest 26 1073741824 1 1 40 60 :=
  Rows.join MidD26P70 MidD26P72

lemma MidD26P74 : Rows midTest 26 1073741824 1 1 27 60 :=
  Rows.join MidD26P69 MidD26P73

lemma MidD26P75 : Rows midTest 26 1073741824 1 1 60 75 :=
  Rows.join MidD26P36 MidD26P37

lemma MidD26P76 : Rows midTest 26 1073741824 1 1 80 95 :=
  Rows.join MidD26P39 MidD26P40

lemma MidD26P77 : Rows midTest 26 1073741824 1 1 75 95 :=
  Rows.join MidD26P38 MidD26P76

lemma MidD26P78 : Rows midTest 26 1073741824 1 1 60 95 :=
  Rows.join MidD26P75 MidD26P77

lemma MidD26P79 : Rows midTest 26 1073741824 1 1 105 138 :=
  Rows.join MidD26P42 MidD26P43

lemma MidD26P80 : Rows midTest 26 1073741824 1 1 95 138 :=
  Rows.join MidD26P41 MidD26P79

lemma MidD26P81 : Rows midTest 26 1073741824 1 1 167 346 :=
  Rows.join MidD26P45 MidD26P46

lemma MidD26P82 : Rows midTest 26 1073741824 1 1 138 346 :=
  Rows.join MidD26P44 MidD26P81

lemma MidD26P83 : Rows midTest 26 1073741824 1 1 95 346 :=
  Rows.join MidD26P80 MidD26P82

lemma MidD26P84 : Rows midTest 26 1073741824 1 1 60 346 :=
  Rows.join MidD26P78 MidD26P83

lemma MidD26P85 : Rows midTest 26 1073741824 1 1 27 346 :=
  Rows.join MidD26P74 MidD26P84

lemma MidD26P86 : Rows midTest 26 1073741824 1 1 1 346 :=
  Rows.join MidD26P65 MidD26P85

lemma MidD26 : Sweep midTest 26 1073741824 1 1 :=
  swept MidD26P86 (by decide +kernel)

lemma MidD30P2 : Rows midTest 30 1073741824 1 1 1 2 :=
  row_ok (n:=6016) MidD30P1 (by decide +kernel)

lemma MidD30P4 : Rows midTest 30 1073741824 1 1 2 3 :=
  row_ok (n:=2176) MidD30P3 (by decide +kernel)

lemma MidD30P6 : Rows midTest 30 1073741824 1 1 3 4 :=
  row_ok (n:=1152) MidD30P5 (by decide +kernel)

lemma MidD30P8 : Rows midTest 30 1073741824 1 1 4 5 :=
  row_ok (n:=768) MidD30P7 (by decide +kernel)

lemma MidD30P10 : Rows midTest 30 1073741824 1 1 5 6 :=
  row_ok (n:=576) MidD30P9 (by decide +kernel)

lemma MidD30P47 : Rows midTest 30 1073741824 1 1 1 3 :=
  Rows.join MidD30P2 MidD30P4

lemma MidD30P48 : Rows midTest 30 1073741824 1 1 4 6 :=
  Rows.join MidD30P8 MidD30P10

lemma MidD30P49 : Rows midTest 30 1073741824 1 1 3 6 :=
  Rows.join MidD30P6 MidD30P48

lemma MidD30P50 : Rows midTest 30 1073741824 1 1 1 6 :=
  Rows.join MidD30P47 MidD30P49

lemma MidD30P51 : Rows midTest 30 1073741824 1 1 6 8 :=
  Rows.join MidD30P11 MidD30P12

lemma MidD30P52 : Rows midTest 30 1073741824 1 1 9 11 :=
  Rows.join MidD30P14 MidD30P15

lemma MidD30P53 : Rows midTest 30 1073741824 1 1 8 11 :=
  Rows.join MidD30P13 MidD30P52

lemma MidD30P54 : Rows midTest 30 1073741824 1 1 6 11 :=
  Rows.join MidD30P51 MidD30P53

lemma MidD30P55 : Rows midTest 30 1073741824 1 1 1 11 :=
  Rows.join MidD30P50 MidD30P54

lemma MidD30P56 : Rows midTest 30 1073741824 1 1 11 13 :=
  Rows.join MidD30P16 MidD30P17

lemma MidD30P57 : Rows midTest 30 1073741824 1 1 14 17 :=
  Rows.join MidD30P19 MidD30P20

lemma MidD30P58 : Rows midTest 30 1073741824 1 1 13 17 :=
  Rows.join MidD30P18 MidD30P57

lemma MidD30P59 : Rows midTest 30 1073741824 1 1 11 17 :=
  Rows.join MidD30P56 MidD30P58

lemma MidD30P60 : Rows midTest 30 1073741824 1 1 17 21 :=
  Rows.join MidD30P21 MidD30P22

lemma MidD30P61 : Rows midTest 30 1073741824 1 1 23 27 :=
  Rows.join MidD30P24 MidD30P25

lemma MidD30P62 : Rows midTest 30 1073741824 1 1 21 27 :=
  Rows.join MidD30P23 MidD30P61

lemma MidD30P63 : Rows midTest 30 1073741824 1 1 17 27 :=
  Rows.join MidD30P60 MidD30P62

lemma MidD30P64 : Rows midTest 30 1073741824 1 1 11 27 :=
  Rows.join MidD30P59 MidD30P63

lemma MidD30P65 : Rows midTest 30 1073741824 1 1 1 27 :=
  Rows.join MidD30P55 MidD30P64

lemma MidD30P66 : Rows midTest 30 1073741824 1 1 27 31 :=
  Rows.join MidD30P26 MidD30P27

lemma MidD30P67 : Rows midTest 30 1073741824 1 1 34 39 :=
  Rows.join MidD30P29 MidD30P30

lemma MidD30P68 : Rows midTest 30 1073741824 1 1 31 39 :=
  Rows.join MidD30P28 MidD30P67

lemma MidD30P69 : Rows midTest 30 1073741824 1 1 27 39 :=
  Rows.join MidD30P66 MidD30P68

lemma MidD30P70 : Rows midTest 30 1073741824 1 1 39 45 :=
  Rows.join MidD30P31 MidD30P32

lemma MidD30P71 : Rows midTest 30 1073741824 1 1 48 57 :=
  Rows.join MidD30P34 MidD30P35

lemma MidD30P72 : Rows midTest 30 1073741824 1 1 45 57 :=
  Rows.join MidD30P33 MidD30P71

lemma MidD30P73 : Rows midTest 30 1073741824 1 1 39 57 :=
  Rows.join MidD30P70 MidD30P72

lemma MidD30P74 : Rows midTest 30 1073741824 1 1 27 57 :=
  Rows.join MidD30P69 MidD30P73

lemma MidD30P75 : Rows midTest 30 1073741824 1 1 57 72 :=
  Rows.join MidD30P36 MidD30P37

lemma MidD30P76 : Rows midTest 30 1073741824 1 1 77 91 :=
  Rows.join MidD30P39 MidD30P40

lemma MidD30P77 : Rows midTest 30 1073741824 1 1 72 91 :=
  Rows.join MidD30P38 MidD30P76

lemma MidD30P78 : Rows midTest 30 1073741824 1 1 57 91 :=
  Rows.join MidD30P75 MidD30P77

lemma MidD30P79 : Rows midTest 30 1073741824 1 1 100 131 :=
  Rows.join MidD30P42 MidD30P43

lemma MidD30P80 : Rows midTest 30 1073741824 1 1 91 131 :=
  Rows.join MidD30P41 MidD30P79

lemma MidD30P81 : Rows midTest 30 1073741824 1 1 159 330 :=
  Rows.join MidD30P45 MidD30P46

lemma MidD30P82 : Rows midTest 30 1073741824 1 1 131 330 :=
  Rows.join MidD30P44 MidD30P81

lemma MidD30P83 : Rows midTest 30 1073741824 1 1 91 330 :=
  Rows.join MidD30P80 MidD30P82

lemma MidD30P84 : Rows midTest 30 1073741824 1 1 57 330 :=
  Rows.join MidD30P78 MidD30P83

lemma MidD30P85 : Rows midTest 30 1073741824 1 1 27 330 :=
  Rows.join MidD30P74 MidD30P84

lemma MidD30P86 : Rows midTest 30 1073741824 1 1 1 330 :=
  Rows.join MidD30P65 MidD30P85

lemma MidD30 : Sweep midTest 30 1073741824 1 1 :=
  swept MidD30P86 (by decide +kernel)

lemma MidD33P2 : Rows midTest 33 1073741824 1 1 1 2 :=
  row_ok (n:=5760) MidD33P1 (by decide +kernel)

lemma MidD33P4 : Rows midTest 33 1073741824 1 1 2 3 :=
  row_ok (n:=2048) MidD33P3 (by decide +kernel)

lemma MidD33P6 : Rows midTest 33 1073741824 1 1 3 4 :=
  row_ok (n:=1152) MidD33P5 (by decide +kernel)

lemma MidD33P8 : Rows midTest 33 1073741824 1 1 4 5 :=
  row_ok (n:=768) MidD33P7 (by decide +kernel)

lemma MidD33P46 : Rows midTest 33 1073741824 1 1 1 3 :=
  Rows.join MidD33P2 MidD33P4

lemma MidD33P47 : Rows midTest 33 1073741824 1 1 4 6 :=
  Rows.join MidD33P8 MidD33P9

lemma MidD33P48 : Rows midTest 33 1073741824 1 1 3 6 :=
  Rows.join MidD33P6 MidD33P47

lemma MidD33P49 : Rows midTest 33 1073741824 1 1 1 6 :=
  Rows.join MidD33P46 MidD33P48

lemma MidD33P50 : Rows midTest 33 1073741824 1 1 6 8 :=
  Rows.join MidD33P10 MidD33P11

lemma MidD33P51 : Rows midTest 33 1073741824 1 1 9 11 :=
  Rows.join MidD33P13 MidD33P14

lemma MidD33P52 : Rows midTest 33 1073741824 1 1 8 11 :=
  Rows.join MidD33P12 MidD33P51

lemma MidD33P53 : Rows midTest 33 1073741824 1 1 6 11 :=
  Rows.join MidD33P50 MidD33P52

lemma MidD33P54 : Rows midTest 33 1073741824 1 1 1 11 :=
  Rows.join MidD33P49 MidD33P53

lemma MidD33P55 : Rows midTest 33 1073741824 1 1 11 13 :=
  Rows.join MidD33P15 MidD33P16

lemma MidD33P56 : Rows midTest 33 1073741824 1 1 14 16 :=
  Rows.join MidD33P18 MidD33P19

lemma MidD33P57 : Rows midTest 33 1073741824 1 1 13 16 :=
  Rows.join MidD33P17 MidD33P56

lemma MidD33P58 : Rows midTest 33 1073741824 1 1 11 16 :=
  Rows.join MidD33P55 MidD33P57

lemma MidD33P59 : Rows midTest 33 1073741824 1 1 16 20 :=
  Rows.join MidD33P20 MidD33P21

lemma MidD33P60 : Rows midTest 33 1073741824 1 1 22 26 :=
  Rows.join MidD33P23 MidD33P24

lemma MidD33P61 : Rows midTest 33 1073741824 1 1 20 26 :=
  Rows.join MidD33P22 MidD33P60

lemma MidD33P62 : Rows midTest 33 1073741824 1 1 16 26 :=
  Rows.join MidD33P59 MidD33P61

lemma MidD33P63 : Rows midTest 33 1073741824 1 1 11 26 :=
  Rows.join MidD33P58 MidD33P62

lemma MidD33P64 : Rows midTest 33 1073741824 1 1 1 26 :=
  Rows.join MidD33P54 MidD33P63

lemma MidD33P65 : Rows midTest 33 1073741824 1 1 26 30 :=
  Rows.join MidD33P25 MidD33P26

lemma MidD33P66 : Rows midTest 33 1073741824 1 1 33 38 :=
  Rows.join MidD33P28 MidD33P29

lemma MidD33P67 : Rows midTest 33 1073741824 1 1 30 38 :=
  Rows.join MidD33P27 MidD33P66

lemma MidD33P68 : Rows midTest 33 1073741824 1 1 26 38 :=
  Rows.join MidD33P65 MidD33P67

lemma MidD33P69 : Rows midTest 33 1073741824 1 1 38 44 :=
  Rows.join MidD33P30 MidD33P31

lemma MidD33P70 : Rows midTest 33 1073741824 1 1 47 55 :=
  Rows.join MidD33P33 MidD33P34

lemma MidD33P71 : Rows midTest 33 1073741824 1 1 44 55 :=
  Rows.join MidD33P32 MidD33P70

lemma MidD33P72 : Rows midTest 33 1073741824 1 1 38 55 :=
  Rows.join MidD33P69 MidD33P71

lemma MidD33P73 : Rows midTest 33 1073741824 1 1 26 55 :=
  Rows.join MidD33P68 MidD33P72

lemma MidD33P74 : Rows midTest 33 1073741824 1 1 55 69 :=
  Rows.join MidD33P35 MidD33P36

lemma MidD33P75 : Rows midTest 33 1073741824 1 1 74 88 :=
  Rows.join MidD33P38 MidD33P39

lemma MidD33P76 : Rows midTest 33 1073741824 1 1 69 88 :=
  Rows.join MidD33P37 MidD33P75

lemma MidD33P77 : Rows midTest 33 1073741824 1 1 55 88 :=
  Rows.join MidD33P74 MidD33P76

lemma MidD33P78 : Rows midTest 33 1073741824 1 1 97 127 :=
  Rows.join MidD33P41 MidD33P42

lemma MidD33P79 : Rows midTest 33 1073741824 1 1 88 127 :=
  Rows.join MidD33P40 MidD33P78

lemma MidD33P80 : Rows midTest 33 1073741824 1 1 154 320 :=
  Rows.join MidD33P44 MidD33P45

lemma MidD33P81 : Rows midTest 33 1073741824 1 1 127 320 :=
  Rows.join MidD33P43 MidD33P80

lemma MidD33P82 : Rows midTest 33 1073741824 1 1 88 320 :=
  Rows.join MidD33P79 MidD33P81

lemma MidD33P83 : Rows midTest 33 1073741824 1 1 55 320 :=
  Rows.join MidD33P77 MidD33P82

lemma MidD33P84 : Rows midTest 33 1073741824 1 1 26 320 :=
  Rows.join MidD33P73 MidD33P83

lemma MidD33P85 : Rows midTest 33 1073741824 1 1 1 320 :=
  Rows.join MidD33P64 MidD33P84

lemma MidD33 : Sweep midTest 33 1073741824 1 1 :=
  swept MidD33P85 (by decide +kernel)

lemma MidD35P2 : Rows midTest 35 1073741824 1 1 1 2 :=
  row_ok (n:=5568) MidD35P1 (by decide +kernel)

lemma MidD35P4 : Rows midTest 35 1073741824 1 1 2 3 :=
  row_ok (n:=1984) MidD35P3 (by decide +kernel)

lemma MidD35P6 : Rows midTest 35 1073741824 1 1 3 4 :=
  row_ok (n:=1088) MidD35P5 (by decide +kernel)

lemma MidD35P8 : Rows midTest 35 1073741824 1 1 4 5 :=
  row_ok (n:=704) MidD35P7 (by decide +kernel)

lemma MidD35P46 : Rows midTest 35 1073741824 1 1 1 3 :=
  Rows.join MidD35P2 MidD35P4

lemma MidD35P47 : Rows midTest 35 1073741824 1 1 4 6 :=
  Rows.join MidD35P8 MidD35P9

lemma MidD35P48 : Rows midTest 35 1073741824 1 1 3 6 :=
  Rows.join MidD35P6 MidD35P47

lemma MidD35P49 : Rows midTest 35 1073741824 1 1 1 6 :=
  Rows.join MidD35P46 MidD35P48

lemma MidD35P50 : Rows midTest 35 1073741824 1 1 6 8 :=
  Rows.join MidD35P10 MidD35P11

lemma MidD35P51 : Rows midTest 35 1073741824 1 1 9 11 :=
  Rows.join MidD35P13 MidD35P14

lemma MidD35P52 : Rows midTest 35 1073741824 1 1 8 11 :=
  Rows.join MidD35P12 MidD35P51

lemma MidD35P53 : Rows midTest 35 1073741824 1 1 6 11 :=
  Rows.join MidD35P50 MidD35P52

lemma MidD35P54 : Rows midTest 35 1073741824 1 1 1 11 :=
  Rows.join MidD35P49 MidD35P53

lemma MidD35P55 : Rows midTest 35 1073741824 1 1 11 13 :=
  Rows.join MidD35P15 MidD35P16

lemma MidD35P56 : Rows midTest 35 1073741824 1 1 14 16 :=
  Rows.join MidD35P18 MidD35P19

lemma MidD35P57 : Rows midTest 35 1073741824 1 1 13 16 :=
  Rows.join MidD35P17 MidD35P56

lemma MidD35P58 : Rows midTest 35 1073741824 1 1 11 16 :=
  Rows.join MidD35P55 MidD35P57

lemma MidD35P59 : Rows midTest 35 1073741824 1 1 16 20 :=
  Rows.join MidD35P20 MidD35P21

lemma MidD35P60 : Rows midTest 35 1073741824 1 1 22 26 :=
  Rows.join MidD35P23 MidD35P24

lemma MidD35P61 : Rows midTest 35 1073741824 1 1 20 26 :=
  Rows.join MidD35P22 MidD35P60

lemma MidD35P62 : Rows midTest 35 1073741824 1 1 16 26 :=
  Rows.join MidD35P59 MidD35P61

lemma MidD35P63 : Rows midTest 35 1073741824 1 1 11 26 :=
  Rows.join MidD35P58 MidD35P62

lemma MidD35P64 : Rows midTest 35 1073741824 1 1 1 26 :=
  Rows.join MidD35P54 MidD35P63

lemma MidD35P65 : Rows midTest 35 1073741824 1 1 26 30 :=
  Rows.join MidD35P25 MidD35P26

lemma MidD35P66 : Rows midTest 35 1073741824 1 1 33 38 :=
  Rows.join MidD35P28 MidD35P29

lemma MidD35P67 : Rows midTest 35 1073741824 1 1 30 38 :=
  Rows.join MidD35P27 MidD35P66

lemma MidD35P68 : Rows midTest 35 1073741824 1 1 26 38 :=
  Rows.join MidD35P65 MidD35P67

lemma MidD35P69 : Rows midTest 35 1073741824 1 1 38 44 :=
  Rows.join MidD35P30 MidD35P31

lemma MidD35P70 : Rows midTest 35 1073741824 1 1 48 57 :=
  Rows.join MidD35P33 MidD35P34

lemma MidD35P71 : Rows midTest 35 1073741824 1 1 44 57 :=
  Rows.join MidD35P32 MidD35P70

lemma MidD35P72 : Rows midTest 35 1073741824 1 1 38 57 :=
  Rows.join MidD35P69 MidD35P71

lemma MidD35P73 : Rows midTest 35 1073741824 1 1 26 57 :=
  Rows.join MidD35P68 MidD35P72

lemma MidD35P74 : Rows midTest 35 1073741824 1 1 57 68 :=
  Rows.join MidD35P35 MidD35P36

lemma MidD35P75 : Rows midTest 35 1073741824 1 1 73 86 :=
  Rows.join MidD35P38 MidD35P39

lemma MidD35P76 : Rows midTest 35 1073741824 1 1 68 86 :=
  Rows.join MidD35P37 MidD35P75

lemma MidD35P77 : Rows midTest 35 1073741824 1 1 57 86 :=
  Rows.join MidD35P74 MidD35P76

lemma MidD35P78 : Rows midTest 35 1073741824 1 1 95 125 :=
  Rows.join MidD35P41 MidD35P42

lemma MidD35P79 : Rows midTest 35 1073741824 1 1 86 125 :=
  Rows.join MidD35P40 MidD35P78

lemma MidD35P80 : Rows midTest 35 1073741824 1 1 151 314 :=
  Rows.join MidD35P44 MidD35P45

lemma MidD35P81 : Rows midTest 35 1073741824 1 1 125 314 :=
  Rows.join MidD35P43 MidD35P80

lemma MidD35P82 : Rows midTest 35 1073741824 1 1 86 314 :=
  Rows.join MidD35P79 MidD35P81

lemma MidD35P83 : Rows midTest 35 1073741824 1 1 57 314 :=
  Rows.join MidD35P77 MidD35P82

lemma MidD35P84 : Rows midTest 35 1073741824 1 1 26 314 :=
  Rows.join MidD35P73 MidD35P83

lemma MidD35P85 : Rows midTest 35 1073741824 1 1 1 314 :=
  Rows.join MidD35P64 MidD35P84

lemma MidD35 : Sweep midTest 35 1073741824 1 1 :=
  swept MidD35P85 (by decide +kernel)

lemma MidD39P2 : Rows midTest 39 1073741824 1 1 1 2 :=
  row_ok (n:=5248) MidD39P1 (by decide +kernel)

lemma MidD39P4 : Rows midTest 39 1073741824 1 1 2 3 :=
  row_ok (n:=1856) MidD39P3 (by decide +kernel)

lemma MidD39P6 : Rows midTest 39 1073741824 1 1 3 4 :=
  row_ok (n:=1024) MidD39P5 (by decide +kernel)

lemma MidD39P8 : Rows midTest 39 1073741824 1 1 4 5 :=
  row_ok (n:=704) MidD39P7 (by decide +kernel)

lemma MidD39P45 : Rows midTest 39 1073741824 1 1 1 3 :=
  Rows.join MidD39P2 MidD39P4

lemma MidD39P46 : Rows midTest 39 1073741824 1 1 4 6 :=
  Rows.join MidD39P8 MidD39P9

lemma MidD39P47 : Rows midTest 39 1073741824 1 1 3 6 :=
  Rows.join MidD39P6 MidD39P46

lemma MidD39P48 : Rows midTest 39 1073741824 1 1 1 6 :=
  Rows.join MidD39P45 MidD39P47

lemma MidD39P49 : Rows midTest 39 1073741824 1 1 6 8 :=
  Rows.join MidD39P10 MidD39P11

lemma MidD39P50 : Rows midTest 39 1073741824 1 1 9 11 :=
  Rows.join MidD39P13 MidD39P14

lemma MidD39P51 : Rows midTest 39 1073741824 1 1 8 11 :=
  Rows.join MidD39P12 MidD39P50

lemma MidD39P52 : Rows midTest 39 1073741824 1 1 6 11 :=
  Rows.join MidD39P49 MidD39P51

lemma MidD39P53 : Rows midTest 39 1073741824 1 1 1 11 :=
  Rows.join MidD39P48 MidD39P52

lemma MidD39P54 : Rows midTest 39 1073741824 1 1 11 13 :=
  Rows.join MidD39P15 MidD39P16

lemma MidD39P55 : Rows midTest 39 1073741824 1 1 14 16 :=
  Rows.join MidD39P18 MidD39P19

lemma MidD39P56 : Rows midTest 39 1073741824 1 1 13 16 :=
  Rows.join MidD39P17 MidD39P55

lemma MidD39P57 : Rows midTest 39 1073741824 1 1 11 16 :=
  Rows.join MidD39P54 MidD39P56

lemma MidD39P58 : Rows midTest 39 1073741824 1 1 16 20 :=
  Rows.join MidD39P20 MidD39P21

lemma MidD39P59 : Rows midTest 39 1073741824 1 1 22 26 :=
  Rows.join MidD39P23 MidD39P24

lemma MidD39P60 : Rows midTest 39 1073741824 1 1 20 26 :=
  Rows.join MidD39P22 MidD39P59

lemma MidD39P61 : Rows midTest 39 1073741824 1 1 16 26 :=
  Rows.join MidD39P58 MidD39P60

lemma MidD39P62 : Rows midTest 39 1073741824 1 1 11 26 :=
  Rows.join MidD39P57 MidD39P61

lemma MidD39P63 : Rows midTest 39 1073741824 1 1 1 26 :=
  Rows.join MidD39P53 MidD39P62

lemma MidD39P64 : Rows midTest 39 1073741824 1 1 26 30 :=
  Rows.join MidD39P25 MidD39P26

lemma MidD39P65 : Rows midTest 39 1073741824 1 1 32 38 :=
  Rows.join MidD39P28 MidD39P29

lemma MidD39P66 : Rows midTest 39 1073741824 1 1 30 38 :=
  Rows.join MidD39P27 MidD39P65

lemma MidD39P67 : Rows midTest 39 1073741824 1 1 26 38 :=
  Rows.join MidD39P64 MidD39P66

lemma MidD39P68 : Rows midTest 39 1073741824 1 1 38 44 :=
  Rows.join MidD39P30 MidD39P31

lemma MidD39P69 : Rows midTest 39 1073741824 1 1 48 58 :=
  Rows.join MidD39P33 MidD39P34

lemma MidD39P70 : Rows midTest 39 1073741824 1 1 44 58 :=
  Rows.join MidD39P32 MidD39P69

lemma MidD39P71 : Rows midTest 39 1073741824 1 1 38 58 :=
  Rows.join MidD39P68 MidD39P70

lemma MidD39P72 : Rows midTest 39 1073741824 1 1 26 58 :=
  Rows.join MidD39P67 MidD39P71

lemma MidD39P73 : Rows midTest 39 1073741824 1 1 58 70 :=
  Rows.join MidD39P35 MidD39P36

lemma MidD39P74 : Rows midTest 39 1073741824 1 1 76 92 :=
  Rows.join MidD39P38 MidD39P39

lemma MidD39P75 : Rows midTest 39 1073741824 1 1 70 92 :=
  Rows.join MidD39P37 MidD39P74

lemma MidD39P76 : Rows midTest 39 1073741824 1 1 58 92 :=
  Rows.join MidD39P73 MidD39P75

lemma MidD39P77 : Rows midTest 39 1073741824 1 1 92 120 :=
  Rows.join MidD39P40 MidD39P41

lemma MidD39P78 : Rows midTest 39 1073741824 1 1 146 302 :=
  Rows.join MidD39P43 MidD39P44

lemma MidD39P79 : Rows midTest 39 1073741824 1 1 120 302 :=
  Rows.join MidD39P42 MidD39P78

lemma MidD39P80 : Rows midTest 39 1073741824 1 1 92 302 :=
  Rows.join MidD39P77 MidD39P79

lemma MidD39P81 : Rows midTest 39 1073741824 1 1 58 302 :=
  Rows.join MidD39P76 MidD39P80

lemma MidD39P82 : Rows midTest 39 1073741824 1 1 26 302 :=
  Rows.join MidD39P72 MidD39P81

lemma MidD39P83 : Rows midTest 39 1073741824 1 1 1 302 :=
  Rows.join MidD39P63 MidD39P82

lemma MidD39 : Sweep midTest 39 1073741824 1 1 :=
  swept MidD39P83 (by decide +kernel)

lemma MidD42P2 : Rows midTest 42 1073741824 1 1 1 2 :=
  row_ok (n:=5056) MidD42P1 (by decide +kernel)

lemma MidD42P4 : Rows midTest 42 1073741824 1 1 2 3 :=
  row_ok (n:=1792) MidD42P3 (by decide +kernel)

lemma MidD42P6 : Rows midTest 42 1073741824 1 1 3 4 :=
  row_ok (n:=1024) MidD42P5 (by decide +kernel)

lemma MidD42P8 : Rows midTest 42 1073741824 1 1 4 5 :=
  row_ok (n:=640) MidD42P7 (by decide +kernel)

lemma MidD42P45 : Rows midTest 42 1073741824 1 1 1 3 :=
  Rows.join MidD42P2 MidD42P4

lemma MidD42P46 : Rows midTest 42 1073741824 1 1 4 6 :=
  Rows.join MidD42P8 MidD42P9

lemma MidD42P47 : Rows midTest 42 1073741824 1 1 3 6 :=
  Rows.join MidD42P6 MidD42P46

lemma MidD42P48 : Rows midTest 42 1073741824 1 1 1 6 :=
  Rows.join MidD42P45 MidD42P47

lemma MidD42P49 : Rows midTest 42 1073741824 1 1 6 8 :=
  Rows.join MidD42P10 MidD42P11

lemma MidD42P50 : Rows midTest 42 1073741824 1 1 9 11 :=
  Rows.join MidD42P13 MidD42P14

lemma MidD42P51 : Rows midTest 42 1073741824 1 1 8 11 :=
  Rows.join MidD42P12 MidD42P50

lemma MidD42P52 : Rows midTest 42 1073741824 1 1 6 11 :=
  Rows.join MidD42P49 MidD42P51

lemma MidD42P53 : Rows midTest 42 1073741824 1 1 1 11 :=
  Rows.join MidD42P48 MidD42P52

lemma MidD42P54 : Rows midTest 42 1073741824 1 1 11 13 :=
  Rows.join MidD42P15 MidD42P16

lemma MidD42P55 : Rows midTest 42 1073741824 1 1 14 16 :=
  Rows.join MidD42P18 MidD42P19

lemma MidD42P56 : Rows midTest 42 1073741824 1 1 13 16 :=
  Rows.join MidD42P17 MidD42P55

lemma MidD42P57 : Rows midTest 42 1073741824 1 1 11 16 :=
  Rows.join MidD42P54 MidD42P56

lemma MidD42P58 : Rows midTest 42 1073741824 1 1 16 20 :=
  Rows.join MidD42P20 MidD42P21

lemma MidD42P59 : Rows midTest 42 1073741824 1 1 22 26 :=
  Rows.join MidD42P23 MidD42P24

lemma MidD42P60 : Rows midTest 42 1073741824 1 1 20 26 :=
  Rows.join MidD42P22 MidD42P59

lemma MidD42P61 : Rows midTest 42 1073741824 1 1 16 26 :=
  Rows.join MidD42P58 MidD42P60

lemma MidD42P62 : Rows midTest 42 1073741824 1 1 11 26 :=
  Rows.join MidD42P57 MidD42P61

lemma MidD42P63 : Rows midTest 42 1073741824 1 1 1 26 :=
  Rows.join MidD42P53 MidD42P62

lemma MidD42P64 : Rows midTest 42 1073741824 1 1 26 30 :=
  Rows.join MidD42P25 MidD42P26

lemma MidD42P65 : Rows midTest 42 1073741824 1 1 32 38 :=
  Rows.join MidD42P28 MidD42P29

lemma MidD42P66 : Rows midTest 42 1073741824 1 1 30 38 :=
  Rows.join MidD42P27 MidD42P65

lemma MidD42P67 : Rows midTest 42 1073741824 1 1 26 38 :=
  Rows.join MidD42P64 MidD42P66

lemma MidD42P68 : Rows midTest 42 1073741824 1 1 38 43 :=
  Rows.join MidD42P30 MidD42P31

lemma MidD42P69 : Rows midTest 42 1073741824 1 1 47 57 :=
  Rows.join MidD42P33 MidD42P34

lemma MidD42P70 : Rows midTest 42 1073741824 1 1 43 57 :=
  Rows.join MidD42P32 MidD42P69

lemma MidD42P71 : Rows midTest 42 1073741824 1 1 38 57 :=
  Rows.join MidD42P68 MidD42P70

lemma MidD42P72 : Rows midTest 42 1073741824 1 1 26 57 :=
  Rows.join MidD42P67 MidD42P71

lemma MidD42P73 : Rows midTest 42 1073741824 1 1 57 69 :=
  Rows.join MidD42P35 MidD42P36

lemma MidD42P74 : Rows midTest 42 1073741824 1 1 74 90 :=
  Rows.join MidD42P38 MidD42P39

lemma MidD42P75 : Rows midTest 42 1073741824 1 1 69 90 :=
  Rows.join MidD42P37 MidD42P74

lemma MidD42P76 : Rows midTest 42 1073741824 1 1 57 90 :=
  Rows.join MidD42P73 MidD42P75

lemma MidD42P77 : Rows midTest 42 1073741824 1 1 90 117 :=
  Rows.join MidD42P40 MidD42P41

lemma MidD42P78 : Rows midTest 42 1073741824 1 1 142 295 :=
  Rows.join MidD42P43 MidD42P44

lemma MidD42P79 : Rows midTest 42 1073741824 1 1 117 295 :=
  Rows.join MidD42P42 MidD42P78

lemma MidD42P80 : Rows midTest 42 1073741824 1 1 90 295 :=
  Rows.join MidD42P77 MidD42P79

lemma MidD42P81 : Rows midTest 42 1073741824 1 1 57 295 :=
  Rows.join MidD42P76 MidD42P80

lemma MidD42P82 : Rows midTest 42 1073741824 1 1 26 295 :=
  Rows.join MidD42P72 MidD42P81

lemma MidD42P83 : Rows midTest 42 1073741824 1 1 1 295 :=
  Rows.join MidD42P63 MidD42P82

lemma MidD42 : Sweep midTest 42 1073741824 1 1 :=
  swept MidD42P83 (by decide +kernel)

lemma MidD55P2 : Rows midTest 55 1073741824 1 1 1 2 :=
  row_ok (n:=4480) MidD55P1 (by decide +kernel)

lemma MidD55P4 : Rows midTest 55 1073741824 1 1 2 3 :=
  row_ok (n:=1600) MidD55P3 (by decide +kernel)

lemma MidD55P6 : Rows midTest 55 1073741824 1 1 3 4 :=
  row_ok (n:=896) MidD55P5 (by decide +kernel)

lemma MidD55P8 : Rows midTest 55 1073741824 1 1 4 5 :=
  row_ok (n:=576) MidD55P7 (by decide +kernel)

lemma MidD55P44 : Rows midTest 55 1073741824 1 1 1 3 :=
  Rows.join MidD55P2 MidD55P4

lemma MidD55P45 : Rows midTest 55 1073741824 1 1 3 5 :=
  Rows.join MidD55P6 MidD55P8

lemma MidD55P46 : Rows midTest 55 1073741824 1 1 1 5 :=
  Rows.join MidD55P44 MidD55P45

lemma MidD55P47 : Rows midTest 55 1073741824 1 1 5 7 :=
  Rows.join MidD55P9 MidD55P10

lemma MidD55P48 : Rows midTest 55 1073741824 1 1 8 10 :=
  Rows.join MidD55P12 MidD55P13

lemma MidD55P49 : Rows midTest 55 1073741824 1 1 7 10 :=
  Rows.join MidD55P11 MidD55P48

lemma MidD55P50 : Rows midTest 55 1073741824 1 1 5 10 :=
  Rows.join MidD55P47 MidD55P49

lemma MidD55P51 : Rows midTest 55 1073741824 1 1 1 10 :=
  Rows.join MidD55P46 MidD55P50

lemma MidD55P52 : Rows midTest 55 1073741824 1 1 10 12 :=
  Rows.join MidD55P14 MidD55P15

lemma MidD55P53 : Rows midTest 55 1073741824 1 1 13 15 :=
  Rows.join MidD55P17 MidD55P18

lemma MidD55P54 : Rows midTest 55 1073741824 1 1 12 15 :=
  Rows.join MidD55P16 MidD55P53

lemma MidD55P55 : Rows midTest 55 1073741824 1 1 10 15 :=
  Rows.join MidD55P52 MidD55P54

lemma MidD55P56 : Rows midTest 55 1073741824 1 1 15 18 :=
  Rows.join MidD55P19 MidD55P20

lemma MidD55P57 : Rows midTest 55 1073741824 1 1 20 24 :=
  Rows.join MidD55P22 MidD55P23

lemma MidD55P58 : Rows midTest 55 1073741824 1 1 18 24 :=
  Rows.join MidD55P21 MidD55P57

lemma MidD55P59 : Rows midTest 55 1073741824 1 1 15 24 :=
  Rows.join MidD55P56 MidD55P58

lemma MidD55P60 : Rows midTest 55 1073741824 1 1 10 24 :=
  Rows.join MidD55P55 MidD55P59

lemma MidD55P61 : Rows midTest 55 1073741824 1 1 1 24 :=
  Rows.join MidD55P51 MidD55P60

lemma MidD55P62 : Rows midTest 55 1073741824 1 1 24 28 :=
  Rows.join MidD55P24 MidD55P25

lemma MidD55P63 : Rows midTest 55 1073741824 1 1 30 36 :=
  Rows.join MidD55P27 MidD55P28

lemma MidD55P64 : Rows midTest 55 1073741824 1 1 28 36 :=
  Rows.join MidD55P26 MidD55P63

lemma MidD55P65 : Rows midTest 55 1073741824 1 1 24 36 :=
  Rows.join MidD55P62 MidD55P64

lemma MidD55P66 : Rows midTest 55 1073741824 1 1 36 41 :=
  Rows.join MidD55P29 MidD55P30

lemma MidD55P67 : Rows midTest 55 1073741824 1 1 45 55 :=
  Rows.join MidD55P32 MidD55P33

lemma MidD55P68 : Rows midTest 55 1073741824 1 1 41 55 :=
  Rows.join MidD55P31 MidD55P67

lemma MidD55P69 : Rows midTest 55 1073741824 1 1 36 55 :=
  Rows.join MidD55P66 MidD55P68

lemma MidD55P70 : Rows midTest 55 1073741824 1 1 24 55 :=
  Rows.join MidD55P65 MidD55P69

lemma MidD55P71 : Rows midTest 55 1073741824 1 1 55 63 :=
  Rows.join MidD55P34 MidD55P35

lemma MidD55P72 : Rows midTest 55 1073741824 1 1 68 82 :=
  Rows.join MidD55P37 MidD55P38

lemma MidD55P73 : Rows midTest 55 1073741824 1 1 63 82 :=
  Rows.join MidD55P36 MidD55P72

lemma MidD55P74 : Rows midTest 55 1073741824 1 1 55 82 :=
  Rows.join MidD55P71 MidD55P73

lemma MidD55P75 : Rows midTest 55 1073741824 1 1 82 107 :=
  Rows.join MidD55P39 MidD55P40

lemma MidD55P76 : Rows midTest 55 1073741824 1 1 130 270 :=
  Rows.join MidD55P42 MidD55P43

lemma MidD55P77 : Rows midTest 55 1073741824 1 1 107 270 :=
  Rows.join MidD55P41 MidD55P76

lemma MidD55P78 : Rows midTest 55 1073741824 1 1 82 270 :=
  Rows.join MidD55P75 MidD55P77

lemma MidD55P79 : Rows midTest 55 1073741824 1 1 55 270 :=
  Rows.join MidD55P74 MidD55P78

lemma MidD55P80 : Rows midTest 55 1073741824 1 1 24 270 :=
  Rows.join MidD55P70 MidD55P79

lemma MidD55P81 : Rows midTest 55 1073741824 1 1 1 270 :=
  Rows.join MidD55P61 MidD55P80

lemma MidD55 : Sweep midTest 55 1073741824 1 1 :=
  swept MidD55P81 (by decide +kernel)

lemma MidD65P2 : Rows midTest 65 1073741824 1 1 1 2 :=
  row_ok (n:=4096) MidD65P1 (by decide +kernel)

lemma MidD65P4 : Rows midTest 65 1073741824 1 1 2 3 :=
  row_ok (n:=1472) MidD65P3 (by decide +kernel)

lemma MidD65P6 : Rows midTest 65 1073741824 1 1 3 4 :=
  row_ok (n:=832) MidD65P5 (by decide +kernel)

lemma MidD65P41 : Rows midTest 65 1073741824 1 1 1 3 :=
  Rows.join MidD65P2 MidD65P4

lemma MidD65P42 : Rows midTest 65 1073741824 1 1 3 5 :=
  Rows.join MidD65P6 MidD65P7

lemma MidD65P43 : Rows midTest 65 1073741824 1 1 1 5 :=
  Rows.join MidD65P41 MidD65P42

lemma MidD65P44 : Rows midTest 65 1073741824 1 1 5 7 :=
  Rows.join MidD65P8 MidD65P9

lemma MidD65P45 : Rows midTest 65 1073741824 1 1 8 10 :=
  Rows.join MidD65P11 MidD65P12

lemma MidD65P46 : Rows midTest 65 1073741824 1 1 7 10 :=
  Rows.join MidD65P10 MidD65P45

lemma MidD65P47 : Rows midTest 65 1073741824 1 1 5 10 :=
  Rows.join MidD65P44 MidD65P46

lemma MidD65P48 : Rows midTest 65 1073741824 1 1 1 10 :=
  Rows.join MidD65P43 MidD65P47

lemma MidD65P49 : Rows midTest 65 1073741824 1 1 10 12 :=
  Rows.join MidD65P13 MidD65P14

lemma MidD65P50 : Rows midTest 65 1073741824 1 1 12 14 :=
  Rows.join MidD65P15 MidD65P16

lemma MidD65P51 : Rows midTest 65 1073741824 1 1 10 14 :=
  Rows.join MidD65P49 MidD65P50

lemma MidD65P52 : Rows midTest 65 1073741824 1 1 14 17 :=
  Rows.join MidD65P17 MidD65P18

lemma MidD65P53 : Rows midTest 65 1073741824 1 1 19 23 :=
  Rows.join MidD65P20 MidD65P21

lemma MidD65P54 : Rows midTest 65 1073741824 1 1 17 23 :=
  Rows.join MidD65P19 MidD65P53

lemma MidD65P55 : Rows midTest 65 1073741824 1 1 14 23 :=
  Rows.join MidD65P52 MidD65P54

lemma MidD65P56 : Rows midTest 65 1073741824 1 1 10 23 :=
  Rows.join MidD65P51 MidD65P55

lemma MidD65P57 : Rows midTest 65 1073741824 1 1 1 23 :=
  Rows.join MidD65P48 MidD65P56

lemma MidD65P58 : Rows midTest 65 1073741824 1 1 23 27 :=
  Rows.join MidD65P22 MidD65P23

lemma MidD65P59 : Rows midTest 65 1073741824 1 1 27 33 :=
  Rows.join MidD65P24 MidD65P25

lemma MidD65P60 : Rows midTest 65 1073741824 1 1 23 33 :=
  Rows.join MidD65P58 MidD65P59

lemma MidD65P61 : Rows midTest 65 1073741824 1 1 33 38 :=
  Rows.join MidD65P26 MidD65P27

lemma MidD65P62 : Rows midTest 65 1073741824 1 1 41 49 :=
  Rows.join MidD65P29 MidD65P30

lemma MidD65P63 : Rows midTest 65 1073741824 1 1 38 49 :=
  Rows.join MidD65P28 MidD65P62

lemma MidD65P64 : Rows midTest 65 1073741824 1 1 33 49 :=
  Rows.join MidD65P61 MidD65P63

lemma MidD65P65 : Rows midTest 65 1073741824 1 1 23 49 :=
  Rows.join MidD65P60 MidD65P64

lemma MidD65P66 : Rows midTest 65 1073741824 1 1 49 59 :=
  Rows.join MidD65P31 MidD65P32

lemma MidD65P67 : Rows midTest 65 1073741824 1 1 64 78 :=
  Rows.join MidD65P34 MidD65P35

lemma MidD65P68 : Rows midTest 65 1073741824 1 1 59 78 :=
  Rows.join MidD65P33 MidD65P67

lemma MidD65P69 : Rows midTest 65 1073741824 1 1 49 78 :=
  Rows.join MidD65P66 MidD65P68

lemma MidD65P70 : Rows midTest 65 1073741824 1 1 78 102 :=
  Rows.join MidD65P36 MidD65P37

lemma MidD65P71 : Rows midTest 65 1073741824 1 1 123 255 :=
  Rows.join MidD65P39 MidD65P40

lemma MidD65P72 : Rows midTest 65 1073741824 1 1 102 255 :=
  Rows.join MidD65P38 MidD65P71

lemma MidD65P73 : Rows midTest 65 1073741824 1 1 78 255 :=
  Rows.join MidD65P70 MidD65P72

lemma MidD65P74 : Rows midTest 65 1073741824 1 1 49 255 :=
  Rows.join MidD65P69 MidD65P73

lemma MidD65P75 : Rows midTest 65 1073741824 1 1 23 255 :=
  Rows.join MidD65P65 MidD65P74

lemma MidD65P76 : Rows midTest 65 1073741824 1 1 1 255 :=
  Rows.join MidD65P57 MidD65P75

lemma MidD65 : Sweep midTest 65 1073741824 1 1 :=
  swept MidD65P76 (by decide +kernel)

lemma MidD66P2 : Rows midTest 66 1073741824 1 1 1 2 :=
  row_ok (n:=4096) MidD66P1 (by decide +kernel)

lemma MidD66P4 : Rows midTest 66 1073741824 1 1 2 3 :=
  row_ok (n:=1472) MidD66P3 (by decide +kernel)

lemma MidD66P6 : Rows midTest 66 1073741824 1 1 3 4 :=
  row_ok (n:=832) MidD66P5 (by decide +kernel)

lemma MidD66P41 : Rows midTest 66 1073741824 1 1 1 3 :=
  Rows.join MidD66P2 MidD66P4

lemma MidD66P42 : Rows midTest 66 1073741824 1 1 3 5 :=
  Rows.join MidD66P6 MidD66P7

lemma MidD66P43 : Rows midTest 66 1073741824 1 1 1 5 :=
  Rows.join MidD66P41 MidD66P42

lemma MidD66P44 : Rows midTest 66 1073741824 1 1 5 7 :=
  Rows.join MidD66P8 MidD66P9

lemma MidD66P45 : Rows midTest 66 1073741824 1 1 8 10 :=
  Rows.join MidD66P11 MidD66P12

lemma MidD66P46 : Rows midTest 66 1073741824 1 1 7 10 :=
  Rows.join MidD66P10 MidD66P45

lemma MidD66P47 : Rows midTest 66 1073741824 1 1 5 10 :=
  Rows.join MidD66P44 MidD66P46

lemma MidD66P48 : Rows midTest 66 1073741824 1 1 1 10 :=
  Rows.join MidD66P43 MidD66P47

lemma MidD66P49 : Rows midTest 66 1073741824 1 1 10 12 :=
  Rows.join MidD66P13 MidD66P14

lemma MidD66P50 : Rows midTest 66 1073741824 1 1 12 14 :=
  Rows.join MidD66P15 MidD66P16

lemma MidD66P51 : Rows midTest 66 1073741824 1 1 10 14 :=
  Rows.join MidD66P49 MidD66P50

lemma MidD66P52 : Rows midTest 66 1073741824 1 1 14 17 :=
  Rows.join MidD66P17 MidD66P18

lemma MidD66P53 : Rows midTest 66 1073741824 1 1 19 23 :=
  Rows.join MidD66P20 MidD66P21

lemma MidD66P54 : Rows midTest 66 1073741824 1 1 17 23 :=
  Rows.join MidD66P19 MidD66P53

lemma MidD66P55 : Rows midTest 66 1073741824 1 1 14 23 :=
  Rows.join MidD66P52 MidD66P54

lemma MidD66P56 : Rows midTest 66 1073741824 1 1 10 23 :=
  Rows.join MidD66P51 MidD66P55

lemma MidD66P57 : Rows midTest 66 1073741824 1 1 1 23 :=
  Rows.join MidD66P48 MidD66P56

lemma MidD66P58 : Rows midTest 66 1073741824 1 1 23 27 :=
  Rows.join MidD66P22 MidD66P23

lemma MidD66P59 : Rows midTest 66 1073741824 1 1 27 32 :=
  Rows.join MidD66P24 MidD66P25

lemma MidD66P60 : Rows midTest 66 1073741824 1 1 23 32 :=
  Rows.join MidD66P58 MidD66P59

lemma MidD66P61 : Rows midTest 66 1073741824 1 1 32 37 :=
  Rows.join MidD66P26 MidD66P27

lemma MidD66P62 : Rows midTest 66 1073741824 1 1 40 49 :=
  Rows.join MidD66P29 MidD66P30

lemma MidD66P63 : Rows midTest 66 1073741824 1 1 37 49 :=
  Rows.join MidD66P28 MidD66P62

lemma MidD66P64 : Rows midTest 66 1073741824 1 1 32 49 :=
  Rows.join MidD66P61 MidD66P63

lemma MidD66P65 : Rows midTest 66 1073741824 1 1 23 49 :=
  Rows.join MidD66P60 MidD66P64

lemma MidD66P66 : Rows midTest 66 1073741824 1 1 49 59 :=
  Rows.join MidD66P31 MidD66P32

lemma MidD66P67 : Rows midTest 66 1073741824 1 1 64 77 :=
  Rows.join MidD66P34 MidD66P35

lemma MidD66P68 : Rows midTest 66 1073741824 1 1 59 77 :=
  Rows.join MidD66P33 MidD66P67

lemma MidD66P69 : Rows midTest 66 1073741824 1 1 49 77 :=
  Rows.join MidD66P66 MidD66P68

lemma MidD66P70 : Rows midTest 66 1073741824 1 1 77 101 :=
  Rows.join MidD66P36 MidD66P37

lemma MidD66P71 : Rows midTest 66 1073741824 1 1 122 254 :=
  Rows.join MidD66P39 MidD66P40

lemma MidD66P72 : Rows midTest 66 1073741824 1 1 101 254 :=
  Rows.join MidD66P38 MidD66P71

lemma MidD66P73 : Rows midTest 66 1073741824 1 1 77 254 :=
  Rows.join MidD66P70 MidD66P72

lemma MidD66P74 : Rows midTest 66 1073741824 1 1 49 254 :=
  Rows.join MidD66P69 MidD66P73

lemma MidD66P75 : Rows midTest 66 1073741824 1 1 23 254 :=
  Rows.join MidD66P65 MidD66P74

lemma MidD66P76 : Rows midTest 66 1073741824 1 1 1 254 :=
  Rows.join MidD66P57 MidD66P75

lemma MidD66 : Sweep midTest 66 1073741824 1 1 :=
  swept MidD66P76 (by decide +kernel)

lemma MidD70P2 : Rows midTest 70 1073741824 1 1 1 2 :=
  row_ok (n:=3968) MidD70P1 (by decide +kernel)

lemma MidD70P4 : Rows midTest 70 1073741824 1 1 2 3 :=
  row_ok (n:=1408) MidD70P3 (by decide +kernel)

lemma MidD70P6 : Rows midTest 70 1073741824 1 1 3 4 :=
  row_ok (n:=768) MidD70P5 (by decide +kernel)

lemma MidD70P41 : Rows midTest 70 1073741824 1 1 1 3 :=
  Rows.join MidD70P2 MidD70P4

lemma MidD70P42 : Rows midTest 70 1073741824 1 1 3 5 :=
  Rows.join MidD70P6 MidD70P7

lemma MidD70P43 : Rows midTest 70 1073741824 1 1 1 5 :=
  Rows.join MidD70P41 MidD70P42

lemma MidD70P44 : Rows midTest 70 1073741824 1 1 5 7 :=
  Rows.join MidD70P8 MidD70P9

lemma MidD70P45 : Rows midTest 70 1073741824 1 1 8 10 :=
  Rows.join MidD70P11 MidD70P12

lemma MidD70P46 : Rows midTest 70 1073741824 1 1 7 10 :=
  Rows.join MidD70P10 MidD70P45

lemma MidD70P47 : Rows midTest 70 1073741824 1 1 5 10 :=
  Rows.join MidD70P44 MidD70P46

lemma MidD70P48 : Rows midTest 70 1073741824 1 1 1 10 :=
  Rows.join MidD70P43 MidD70P47

lemma MidD70P49 : Rows midTest 70 1073741824 1 1 10 12 :=
  Rows.join MidD70P13 MidD70P14

lemma MidD70P50 : Rows midTest 70 1073741824 1 1 12 14 :=
  Rows.join MidD70P15 MidD70P16

lemma MidD70P51 : Rows midTest 70 1073741824 1 1 10 14 :=
  Rows.join MidD70P49 MidD70P50

lemma MidD70P52 : Rows midTest 70 1073741824 1 1 14 17 :=
  Rows.join MidD70P17 MidD70P18

lemma MidD70P53 : Rows midTest 70 1073741824 1 1 19 23 :=
  Rows.join MidD70P20 MidD70P21

lemma MidD70P54 : Rows midTest 70 1073741824 1 1 17 23 :=
  Rows.join MidD70P19 MidD70P53

lemma MidD70P55 : Rows midTest 70 1073741824 1 1 14 23 :=
  Rows.join MidD70P52 MidD70P54

lemma MidD70P56 : Rows midTest 70 1073741824 1 1 10 23 :=
  Rows.join MidD70P51 MidD70P55

lemma MidD70P57 : Rows midTest 70 1073741824 1 1 1 23 :=
  Rows.join MidD70P48 MidD70P56

lemma MidD70P58 : Rows midTest 70 1073741824 1 1 23 27 :=
  Rows.join MidD70P22 MidD70P23

lemma MidD70P59 : Rows midTest 70 1073741824 1 1 27 33 :=
  Rows.join MidD70P24 MidD70P25

lemma MidD70P60 : Rows midTest 70 1073741824 1 1 23 33 :=
  Rows.join MidD70P58 MidD70P59

lemma MidD70P61 : Rows midTest 70 1073741824 1 1 33 38 :=
  Rows.join MidD70P26 MidD70P27

lemma MidD70P62 : Rows midTest 70 1073741824 1 1 41 51 :=
  Rows.join MidD70P29 MidD70P30

lemma MidD70P63 : Rows midTest 70 1073741824 1 1 38 51 :=
  Rows.join MidD70P28 MidD70P62

lemma MidD70P64 : Rows midTest 70 1073741824 1 1 33 51 :=
  Rows.join MidD70P61 MidD70P63

lemma MidD70P65 : Rows midTest 70 1073741824 1 1 23 51 :=
  Rows.join MidD70P60 MidD70P64

lemma MidD70P66 : Rows midTest 70 1073741824 1 1 51 58 :=
  Rows.join MidD70P31 MidD70P32

lemma MidD70P67 : Rows midTest 70 1073741824 1 1 63 76 :=
  Rows.join MidD70P34 MidD70P35

lemma MidD70P68 : Rows midTest 70 1073741824 1 1 58 76 :=
  Rows.join MidD70P33 MidD70P67

lemma MidD70P69 : Rows midTest 70 1073741824 1 1 51 76 :=
  Rows.join MidD70P66 MidD70P68

lemma MidD70P70 : Rows midTest 70 1073741824 1 1 76 99 :=
  Rows.join MidD70P36 MidD70P37

lemma MidD70P71 : Rows midTest 70 1073741824 1 1 120 249 :=
  Rows.join MidD70P39 MidD70P40

lemma MidD70P72 : Rows midTest 70 1073741824 1 1 99 249 :=
  Rows.join MidD70P38 MidD70P71

lemma MidD70P73 : Rows midTest 70 1073741824 1 1 76 249 :=
  Rows.join MidD70P70 MidD70P72

lemma MidD70P74 : Rows midTest 70 1073741824 1 1 51 249 :=
  Rows.join MidD70P69 MidD70P73

lemma MidD70P75 : Rows midTest 70 1073741824 1 1 23 249 :=
  Rows.join MidD70P65 MidD70P74

lemma MidD70P76 : Rows midTest 70 1073741824 1 1 1 249 :=
  Rows.join MidD70P57 MidD70P75

lemma MidD70 : Sweep midTest 70 1073741824 1 1 :=
  swept MidD70P76 (by decide +kernel)

lemma MidD77P2 : Rows midTest 77 1073741824 1 1 1 2 :=
  row_ok (n:=3776) MidD77P1 (by decide +kernel)

lemma MidD77P4 : Rows midTest 77 1073741824 1 1 2 3 :=
  row_ok (n:=1344) MidD77P3 (by decide +kernel)

lemma MidD77P6 : Rows midTest 77 1073741824 1 1 3 4 :=
  row_ok (n:=768) MidD77P5 (by decide +kernel)

lemma MidD77P41 : Rows midTest 77 1073741824 1 1 1 3 :=
  Rows.join MidD77P2 MidD77P4

lemma MidD77P42 : Rows midTest 77 1073741824 1 1 3 5 :=
  Rows.join MidD77P6 MidD77P7

lemma MidD77P43 : Rows midTest 77 1073741824 1 1 1 5 :=
  Rows.join MidD77P41 MidD77P42

lemma MidD77P44 : Rows midTest 77 1073741824 1 1 5 7 :=
  Rows.join MidD77P8 MidD77P9

lemma MidD77P45 : Rows midTest 77 1073741824 1 1 8 10 :=
  Rows.join MidD77P11 MidD77P12

lemma MidD77P46 : Rows midTest 77 1073741824 1 1 7 10 :=
  Rows.join MidD77P10 MidD77P45

lemma MidD77P47 : Rows midTest 77 1073741824 1 1 5 10 :=
  Rows.join MidD77P44 MidD77P46

lemma MidD77P48 : Rows midTest 77 1073741824 1 1 1 10 :=
  Rows.join MidD77P43 MidD77P47

lemma MidD77P49 : Rows midTest 77 1073741824 1 1 10 12 :=
  Rows.join MidD77P13 MidD77P14

lemma MidD77P50 : Rows midTest 77 1073741824 1 1 12 14 :=
  Rows.join MidD77P15 MidD77P16

lemma MidD77P51 : Rows midTest 77 1073741824 1 1 10 14 :=
  Rows.join MidD77P49 MidD77P50

lemma MidD77P52 : Rows midTest 77 1073741824 1 1 14 16 :=
  Rows.join MidD77P17 MidD77P18

lemma MidD77P53 : Rows midTest 77 1073741824 1 1 18 22 :=
  Rows.join MidD77P20 MidD77P21

lemma MidD77P54 : Rows midTest 77 1073741824 1 1 16 22 :=
  Rows.join MidD77P19 MidD77P53

lemma MidD77P55 : Rows midTest 77 1073741824 1 1 14 22 :=
  Rows.join MidD77P52 MidD77P54

lemma MidD77P56 : Rows midTest 77 1073741824 1 1 10 22 :=
  Rows.join MidD77P51 MidD77P55

lemma MidD77P57 : Rows midTest 77 1073741824 1 1 1 22 :=
  Rows.join MidD77P48 MidD77P56

lemma MidD77P58 : Rows midTest 77 1073741824 1 1 22 26 :=
  Rows.join MidD77P22 MidD77P23

lemma MidD77P59 : Rows midTest 77 1073741824 1 1 26 30 :=
  Rows.join MidD77P24 MidD77P25

lemma MidD77P60 : Rows midTest 77 1073741824 1 1 22 30 :=
  Rows.join MidD77P58 MidD77P59

lemma MidD77P61 : Rows midTest 77 1073741824 1 1 30 36 :=
  Rows.join MidD77P26 MidD77P27

lemma MidD77P62 : Rows midTest 77 1073741824 1 1 38 46 :=
  Rows.join MidD77P29 MidD77P30

lemma MidD77P63 : Rows midTest 77 1073741824 1 1 36 46 :=
  Rows.join MidD77P28 MidD77P62

lemma MidD77P64 : Rows midTest 77 1073741824 1 1 30 46 :=
  Rows.join MidD77P61 MidD77P63

lemma MidD77P65 : Rows midTest 77 1073741824 1 1 22 46 :=
  Rows.join MidD77P60 MidD77P64

lemma MidD77P66 : Rows midTest 77 1073741824 1 1 46 56 :=
  Rows.join MidD77P31 MidD77P32

lemma MidD77P67 : Rows midTest 77 1073741824 1 1 61 73 :=
  Rows.join MidD77P34 MidD77P35

lemma MidD77P68 : Rows midTest 77 1073741824 1 1 56 73 :=
  Rows.join MidD77P33 MidD77P67

lemma MidD77P69 : Rows midTest 77 1073741824 1 1 46 73 :=
  Rows.join MidD77P66 MidD77P68

lemma MidD77P70 : Rows midTest 77 1073741824 1 1 73 96 :=
  Rows.join MidD77P36 MidD77P37

end Neighbours.Sieve
