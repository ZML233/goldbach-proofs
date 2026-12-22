import Conjectures.TriangleLogSaving.J05.Minors00
import Conjectures.TriangleLogSaving.J05.Minors01
import Conjectures.TriangleLogSaving.J05.Minors02
import Conjectures.TriangleLogSaving.J05.Minors03
import Conjectures.TriangleLogSaving.J05.Minors04
import Conjectures.TriangleLogSaving.J05.Minors05
import Conjectures.TriangleLogSaving.J05.Minors06
import Conjectures.TriangleLogSaving.J05.Minors07
import Conjectures.TriangleLogSaving.J05.Minors08
import Conjectures.TriangleLogSaving.J05.Minors09
import Conjectures.TriangleLogSaving.J05.Minors10
import Conjectures.TriangleLogSaving.J05.Minors11
import Conjectures.TriangleLogSaving.J05.Minors12
import Conjectures.TriangleLogSaving.J05.Minors13
import Conjectures.TriangleLogSaving.J05.Minors14
import Conjectures.TriangleLogSaving.J05.Minors15
import Conjectures.TriangleLogSaving.J05.Minors16
import Conjectures.TriangleLogSaving.J05.Minors17
import Conjectures.TriangleLogSaving.J05.Minors18
import Conjectures.TriangleLogSaving.J05.Minors19
import Conjectures.TriangleLogSaving.J05.Minors20
import Conjectures.TriangleLogSaving.J05.Minors21
import Conjectures.TriangleLogSaving.J05.Minors22
import Conjectures.TriangleLogSaving.J05.Minors23
import Conjectures.TriangleLogSaving.J05.Minors24
import Conjectures.TriangleLogSaving.J05.Minors25
import Conjectures.TriangleLogSaving.J05.Minors26
import Conjectures.TriangleLogSaving.J05.Minors27
import Conjectures.TriangleLogSaving.J05.Minors28
import Conjectures.TriangleLogSaving.J05.Minors29
import Conjectures.TriangleLogSaving.J05.Minors30
import Conjectures.TriangleLogSaving.J05.Minors31
import Conjectures.TriangleLogSaving.J05.Minors32
import Conjectures.TriangleLogSaving.J05.Minors33
import Conjectures.TriangleLogSaving.J05.Minors34
import Conjectures.TriangleLogSaving.J05.Minors35
import Conjectures.TriangleLogSaving.J05.Minors36
import Conjectures.TriangleLogSaving.J05.Minors37

namespace JFive
set_option maxHeartbeats 10000000 in
theorem all_bands (i : ℕ) (hi : i < 915) : checkAt i = true := by
  by_cases h0 : i < 3
  · exact bandOK0 i (by omega) h0
  by_cases h1 : i < 7
  · exact bandOK1 i (by omega) h1
  by_cases h2 : i < 11
  · exact bandOK2 i (by omega) h2
  by_cases h3 : i < 15
  · exact bandOK3 i (by omega) h3
  by_cases h4 : i < 19
  · exact bandOK4 i (by omega) h4
  by_cases h5 : i < 24
  · exact bandOK5 i (by omega) h5
  by_cases h6 : i < 30
  · exact bandOK6 i (by omega) h6
  by_cases h7 : i < 36
  · exact bandOK7 i (by omega) h7
  by_cases h8 : i < 40
  · exact bandOK8 i (by omega) h8
  by_cases h9 : i < 46
  · exact bandOK9 i (by omega) h9
  by_cases h10 : i < 51
  · exact bandOK10 i (by omega) h10
  by_cases h11 : i < 56
  · exact bandOK11 i (by omega) h11
  by_cases h12 : i < 61
  · exact bandOK12 i (by omega) h12
  by_cases h13 : i < 66
  · exact bandOK13 i (by omega) h13
  by_cases h14 : i < 71
  · exact bandOK14 i (by omega) h14
  by_cases h15 : i < 77
  · exact bandOK15 i (by omega) h15
  by_cases h16 : i < 84
  · exact bandOK16 i (by omega) h16
  by_cases h17 : i < 90
  · exact bandOK17 i (by omega) h17
  by_cases h18 : i < 96
  · exact bandOK18 i (by omega) h18
  by_cases h19 : i < 102
  · exact bandOK19 i (by omega) h19
  by_cases h20 : i < 110
  · exact bandOK20 i (by omega) h20
  by_cases h21 : i < 119
  · exact bandOK21 i (by omega) h21
  by_cases h22 : i < 127
  · exact bandOK22 i (by omega) h22
  by_cases h23 : i < 136
  · exact bandOK23 i (by omega) h23
  by_cases h24 : i < 145
  · exact bandOK24 i (by omega) h24
  by_cases h25 : i < 155
  · exact bandOK25 i (by omega) h25
  by_cases h26 : i < 167
  · exact bandOK26 i (by omega) h26
  by_cases h27 : i < 186
  · exact bandOK27 i (by omega) h27
  by_cases h28 : i < 286
  · exact bandOK28 i (by omega) h28
  by_cases h29 : i < 386
  · exact bandOK29 i (by omega) h29
  by_cases h30 : i < 486
  · exact bandOK30 i (by omega) h30
  by_cases h31 : i < 554
  · exact bandOK31 i (by omega) h31
  by_cases h32 : i < 589
  · exact bandOK32 i (by omega) h32
  by_cases h33 : i < 634
  · exact bandOK33 i (by omega) h33
  by_cases h34 : i < 710
  · exact bandOK34 i (by omega) h34
  by_cases h35 : i < 890
  · exact bandOK35 i (by omega) h35
  by_cases h36 : i < 906
  · exact bandOK36 i (by omega) h36
  by_cases h37 : i < 915
  · exact bandOK37 i (by omega) h37
  omega
end JFive
