import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p7b0 : slice 7 0=true := by decide +kernel
private theorem p7b1 : slice 7 1=true := by decide +kernel
private theorem p7b2 : slice 7 2=true := by decide +kernel
private theorem p7b3 : slice 7 3=true := by decide +kernel
private theorem p7b4 : slice 7 4=true := by decide +kernel
private theorem p7b5 : slice 7 5=true := by decide +kernel
private theorem p7b6 : slice 7 6=true := by decide +kernel
private theorem p7b7 : slice 7 7=true := by decide +kernel
private theorem p7b8 : slice 7 8=true := by decide +kernel
private theorem p7b9 : slice 7 9=true := by decide +kernel
private theorem p7b10 : slice 7 10=true := by decide +kernel
private theorem p7b11 : slice 7 11=true := by decide +kernel
private theorem p7b12 : slice 7 12=true := by decide +kernel
private theorem p7b13 : slice 7 13=true := by decide +kernel
private theorem p7b14 : slice 7 14=true := by decide +kernel
private theorem p7b15 : slice 7 15=true := by decide +kernel
private theorem p7b16 : slice 7 16=true := by decide +kernel
private theorem p7b17 : slice 7 17=true := by decide +kernel
private theorem p7b18 : slice 7 18=true := by decide +kernel
private theorem p7b19 : slice 7 19=true := by decide +kernel
private theorem p7b20 : slice 7 20=true := by decide +kernel
private theorem p7b21 : slice 7 21=true := by decide +kernel
private theorem p7b22 : slice 7 22=true := by decide +kernel
private theorem p7b23 : slice 7 23=true := by decide +kernel
private theorem p7b24 : slice 7 24=true := by decide +kernel
theorem sum7 (b : Fin 25) : slice 7 b.val=true := by
  fin_cases b
  · exact p7b0
  · exact p7b1
  · exact p7b2
  · exact p7b3
  · exact p7b4
  · exact p7b5
  · exact p7b6
  · exact p7b7
  · exact p7b8
  · exact p7b9
  · exact p7b10
  · exact p7b11
  · exact p7b12
  · exact p7b13
  · exact p7b14
  · exact p7b15
  · exact p7b16
  · exact p7b17
  · exact p7b18
  · exact p7b19
  · exact p7b20
  · exact p7b21
  · exact p7b22
  · exact p7b23
  · exact p7b24
end Conjectures.TriangleLogSaving.Jg01Data
