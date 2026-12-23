import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p6b0 : slice 6 0=true := by decide +kernel
private theorem p6b1 : slice 6 1=true := by decide +kernel
private theorem p6b2 : slice 6 2=true := by decide +kernel
private theorem p6b3 : slice 6 3=true := by decide +kernel
private theorem p6b4 : slice 6 4=true := by decide +kernel
private theorem p6b5 : slice 6 5=true := by decide +kernel
private theorem p6b6 : slice 6 6=true := by decide +kernel
private theorem p6b7 : slice 6 7=true := by decide +kernel
private theorem p6b8 : slice 6 8=true := by decide +kernel
private theorem p6b9 : slice 6 9=true := by decide +kernel
private theorem p6b10 : slice 6 10=true := by decide +kernel
private theorem p6b11 : slice 6 11=true := by decide +kernel
private theorem p6b12 : slice 6 12=true := by decide +kernel
private theorem p6b13 : slice 6 13=true := by decide +kernel
private theorem p6b14 : slice 6 14=true := by decide +kernel
private theorem p6b15 : slice 6 15=true := by decide +kernel
private theorem p6b16 : slice 6 16=true := by decide +kernel
private theorem p6b17 : slice 6 17=true := by decide +kernel
private theorem p6b18 : slice 6 18=true := by decide +kernel
private theorem p6b19 : slice 6 19=true := by decide +kernel
private theorem p6b20 : slice 6 20=true := by decide +kernel
private theorem p6b21 : slice 6 21=true := by decide +kernel
private theorem p6b22 : slice 6 22=true := by decide +kernel
private theorem p6b23 : slice 6 23=true := by decide +kernel
private theorem p6b24 : slice 6 24=true := by decide +kernel
theorem sum6 (b : Fin 25) : slice 6 b.val=true := by
  fin_cases b
  · exact p6b0
  · exact p6b1
  · exact p6b2
  · exact p6b3
  · exact p6b4
  · exact p6b5
  · exact p6b6
  · exact p6b7
  · exact p6b8
  · exact p6b9
  · exact p6b10
  · exact p6b11
  · exact p6b12
  · exact p6b13
  · exact p6b14
  · exact p6b15
  · exact p6b16
  · exact p6b17
  · exact p6b18
  · exact p6b19
  · exact p6b20
  · exact p6b21
  · exact p6b22
  · exact p6b23
  · exact p6b24
end Conjectures.TriangleLogSaving.Jg01Data
