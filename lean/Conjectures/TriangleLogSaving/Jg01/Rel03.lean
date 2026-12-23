import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p3b0 : slice 3 0=true := by decide +kernel
private theorem p3b1 : slice 3 1=true := by decide +kernel
private theorem p3b2 : slice 3 2=true := by decide +kernel
private theorem p3b3 : slice 3 3=true := by decide +kernel
private theorem p3b4 : slice 3 4=true := by decide +kernel
private theorem p3b5 : slice 3 5=true := by decide +kernel
private theorem p3b6 : slice 3 6=true := by decide +kernel
private theorem p3b7 : slice 3 7=true := by decide +kernel
private theorem p3b8 : slice 3 8=true := by decide +kernel
private theorem p3b9 : slice 3 9=true := by decide +kernel
private theorem p3b10 : slice 3 10=true := by decide +kernel
private theorem p3b11 : slice 3 11=true := by decide +kernel
private theorem p3b12 : slice 3 12=true := by decide +kernel
private theorem p3b13 : slice 3 13=true := by decide +kernel
private theorem p3b14 : slice 3 14=true := by decide +kernel
private theorem p3b15 : slice 3 15=true := by decide +kernel
private theorem p3b16 : slice 3 16=true := by decide +kernel
private theorem p3b17 : slice 3 17=true := by decide +kernel
private theorem p3b18 : slice 3 18=true := by decide +kernel
private theorem p3b19 : slice 3 19=true := by decide +kernel
private theorem p3b20 : slice 3 20=true := by decide +kernel
private theorem p3b21 : slice 3 21=true := by decide +kernel
private theorem p3b22 : slice 3 22=true := by decide +kernel
private theorem p3b23 : slice 3 23=true := by decide +kernel
private theorem p3b24 : slice 3 24=true := by decide +kernel
theorem sum3 (b : Fin 25) : slice 3 b.val=true := by
  fin_cases b
  · exact p3b0
  · exact p3b1
  · exact p3b2
  · exact p3b3
  · exact p3b4
  · exact p3b5
  · exact p3b6
  · exact p3b7
  · exact p3b8
  · exact p3b9
  · exact p3b10
  · exact p3b11
  · exact p3b12
  · exact p3b13
  · exact p3b14
  · exact p3b15
  · exact p3b16
  · exact p3b17
  · exact p3b18
  · exact p3b19
  · exact p3b20
  · exact p3b21
  · exact p3b22
  · exact p3b23
  · exact p3b24
end Conjectures.TriangleLogSaving.Jg01Data
