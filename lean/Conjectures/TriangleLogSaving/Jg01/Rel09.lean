import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p9b0 : slice 9 0=true := by decide +kernel
private theorem p9b1 : slice 9 1=true := by decide +kernel
private theorem p9b2 : slice 9 2=true := by decide +kernel
private theorem p9b3 : slice 9 3=true := by decide +kernel
private theorem p9b4 : slice 9 4=true := by decide +kernel
private theorem p9b5 : slice 9 5=true := by decide +kernel
private theorem p9b6 : slice 9 6=true := by decide +kernel
private theorem p9b7 : slice 9 7=true := by decide +kernel
private theorem p9b8 : slice 9 8=true := by decide +kernel
private theorem p9b9 : slice 9 9=true := by decide +kernel
private theorem p9b10 : slice 9 10=true := by decide +kernel
private theorem p9b11 : slice 9 11=true := by decide +kernel
private theorem p9b12 : slice 9 12=true := by decide +kernel
private theorem p9b13 : slice 9 13=true := by decide +kernel
private theorem p9b14 : slice 9 14=true := by decide +kernel
private theorem p9b15 : slice 9 15=true := by decide +kernel
private theorem p9b16 : slice 9 16=true := by decide +kernel
private theorem p9b17 : slice 9 17=true := by decide +kernel
private theorem p9b18 : slice 9 18=true := by decide +kernel
private theorem p9b19 : slice 9 19=true := by decide +kernel
private theorem p9b20 : slice 9 20=true := by decide +kernel
private theorem p9b21 : slice 9 21=true := by decide +kernel
private theorem p9b22 : slice 9 22=true := by decide +kernel
private theorem p9b23 : slice 9 23=true := by decide +kernel
private theorem p9b24 : slice 9 24=true := by decide +kernel
theorem sum9 (b : Fin 25) : slice 9 b.val=true := by
  fin_cases b
  · exact p9b0
  · exact p9b1
  · exact p9b2
  · exact p9b3
  · exact p9b4
  · exact p9b5
  · exact p9b6
  · exact p9b7
  · exact p9b8
  · exact p9b9
  · exact p9b10
  · exact p9b11
  · exact p9b12
  · exact p9b13
  · exact p9b14
  · exact p9b15
  · exact p9b16
  · exact p9b17
  · exact p9b18
  · exact p9b19
  · exact p9b20
  · exact p9b21
  · exact p9b22
  · exact p9b23
  · exact p9b24
end Conjectures.TriangleLogSaving.Jg01Data
