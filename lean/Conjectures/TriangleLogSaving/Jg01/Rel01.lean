import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p1b0 : slice 1 0=true := by decide +kernel
private theorem p1b1 : slice 1 1=true := by decide +kernel
private theorem p1b2 : slice 1 2=true := by decide +kernel
private theorem p1b3 : slice 1 3=true := by decide +kernel
private theorem p1b4 : slice 1 4=true := by decide +kernel
private theorem p1b5 : slice 1 5=true := by decide +kernel
private theorem p1b6 : slice 1 6=true := by decide +kernel
private theorem p1b7 : slice 1 7=true := by decide +kernel
private theorem p1b8 : slice 1 8=true := by decide +kernel
private theorem p1b9 : slice 1 9=true := by decide +kernel
private theorem p1b10 : slice 1 10=true := by decide +kernel
private theorem p1b11 : slice 1 11=true := by decide +kernel
private theorem p1b12 : slice 1 12=true := by decide +kernel
private theorem p1b13 : slice 1 13=true := by decide +kernel
private theorem p1b14 : slice 1 14=true := by decide +kernel
private theorem p1b15 : slice 1 15=true := by decide +kernel
private theorem p1b16 : slice 1 16=true := by decide +kernel
private theorem p1b17 : slice 1 17=true := by decide +kernel
private theorem p1b18 : slice 1 18=true := by decide +kernel
private theorem p1b19 : slice 1 19=true := by decide +kernel
private theorem p1b20 : slice 1 20=true := by decide +kernel
private theorem p1b21 : slice 1 21=true := by decide +kernel
private theorem p1b22 : slice 1 22=true := by decide +kernel
private theorem p1b23 : slice 1 23=true := by decide +kernel
private theorem p1b24 : slice 1 24=true := by decide +kernel
theorem sum1 (b : Fin 25) : slice 1 b.val=true := by
  fin_cases b
  · exact p1b0
  · exact p1b1
  · exact p1b2
  · exact p1b3
  · exact p1b4
  · exact p1b5
  · exact p1b6
  · exact p1b7
  · exact p1b8
  · exact p1b9
  · exact p1b10
  · exact p1b11
  · exact p1b12
  · exact p1b13
  · exact p1b14
  · exact p1b15
  · exact p1b16
  · exact p1b17
  · exact p1b18
  · exact p1b19
  · exact p1b20
  · exact p1b21
  · exact p1b22
  · exact p1b23
  · exact p1b24
end Conjectures.TriangleLogSaving.Jg01Data
