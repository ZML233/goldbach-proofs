import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p10b0 : slice 10 0=true := by decide +kernel
private theorem p10b1 : slice 10 1=true := by decide +kernel
private theorem p10b2 : slice 10 2=true := by decide +kernel
private theorem p10b3 : slice 10 3=true := by decide +kernel
private theorem p10b4 : slice 10 4=true := by decide +kernel
private theorem p10b5 : slice 10 5=true := by decide +kernel
private theorem p10b6 : slice 10 6=true := by decide +kernel
private theorem p10b7 : slice 10 7=true := by decide +kernel
private theorem p10b8 : slice 10 8=true := by decide +kernel
private theorem p10b9 : slice 10 9=true := by decide +kernel
private theorem p10b10 : slice 10 10=true := by decide +kernel
private theorem p10b11 : slice 10 11=true := by decide +kernel
private theorem p10b12 : slice 10 12=true := by decide +kernel
private theorem p10b13 : slice 10 13=true := by decide +kernel
private theorem p10b14 : slice 10 14=true := by decide +kernel
private theorem p10b15 : slice 10 15=true := by decide +kernel
private theorem p10b16 : slice 10 16=true := by decide +kernel
private theorem p10b17 : slice 10 17=true := by decide +kernel
private theorem p10b18 : slice 10 18=true := by decide +kernel
private theorem p10b19 : slice 10 19=true := by decide +kernel
private theorem p10b20 : slice 10 20=true := by decide +kernel
private theorem p10b21 : slice 10 21=true := by decide +kernel
private theorem p10b22 : slice 10 22=true := by decide +kernel
private theorem p10b23 : slice 10 23=true := by decide +kernel
private theorem p10b24 : slice 10 24=true := by decide +kernel
theorem sum10 (b : Fin 25) : slice 10 b.val=true := by
  fin_cases b
  · exact p10b0
  · exact p10b1
  · exact p10b2
  · exact p10b3
  · exact p10b4
  · exact p10b5
  · exact p10b6
  · exact p10b7
  · exact p10b8
  · exact p10b9
  · exact p10b10
  · exact p10b11
  · exact p10b12
  · exact p10b13
  · exact p10b14
  · exact p10b15
  · exact p10b16
  · exact p10b17
  · exact p10b18
  · exact p10b19
  · exact p10b20
  · exact p10b21
  · exact p10b22
  · exact p10b23
  · exact p10b24
end Conjectures.TriangleLogSaving.Jg01Data
