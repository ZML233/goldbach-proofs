import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p2b0 : slice 2 0=true := by decide +kernel
private theorem p2b1 : slice 2 1=true := by decide +kernel
private theorem p2b2 : slice 2 2=true := by decide +kernel
private theorem p2b3 : slice 2 3=true := by decide +kernel
private theorem p2b4 : slice 2 4=true := by decide +kernel
private theorem p2b5 : slice 2 5=true := by decide +kernel
private theorem p2b6 : slice 2 6=true := by decide +kernel
private theorem p2b7 : slice 2 7=true := by decide +kernel
private theorem p2b8 : slice 2 8=true := by decide +kernel
private theorem p2b9 : slice 2 9=true := by decide +kernel
private theorem p2b10 : slice 2 10=true := by decide +kernel
private theorem p2b11 : slice 2 11=true := by decide +kernel
private theorem p2b12 : slice 2 12=true := by decide +kernel
private theorem p2b13 : slice 2 13=true := by decide +kernel
private theorem p2b14 : slice 2 14=true := by decide +kernel
private theorem p2b15 : slice 2 15=true := by decide +kernel
private theorem p2b16 : slice 2 16=true := by decide +kernel
private theorem p2b17 : slice 2 17=true := by decide +kernel
private theorem p2b18 : slice 2 18=true := by decide +kernel
private theorem p2b19 : slice 2 19=true := by decide +kernel
private theorem p2b20 : slice 2 20=true := by decide +kernel
private theorem p2b21 : slice 2 21=true := by decide +kernel
private theorem p2b22 : slice 2 22=true := by decide +kernel
private theorem p2b23 : slice 2 23=true := by decide +kernel
private theorem p2b24 : slice 2 24=true := by decide +kernel
theorem sum2 (b : Fin 25) : slice 2 b.val=true := by
  fin_cases b
  · exact p2b0
  · exact p2b1
  · exact p2b2
  · exact p2b3
  · exact p2b4
  · exact p2b5
  · exact p2b6
  · exact p2b7
  · exact p2b8
  · exact p2b9
  · exact p2b10
  · exact p2b11
  · exact p2b12
  · exact p2b13
  · exact p2b14
  · exact p2b15
  · exact p2b16
  · exact p2b17
  · exact p2b18
  · exact p2b19
  · exact p2b20
  · exact p2b21
  · exact p2b22
  · exact p2b23
  · exact p2b24
end Conjectures.TriangleLogSaving.Jg01Data
