import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p8b0 : slice 8 0=true := by decide +kernel
private theorem p8b1 : slice 8 1=true := by decide +kernel
private theorem p8b2 : slice 8 2=true := by decide +kernel
private theorem p8b3 : slice 8 3=true := by decide +kernel
private theorem p8b4 : slice 8 4=true := by decide +kernel
private theorem p8b5 : slice 8 5=true := by decide +kernel
private theorem p8b6 : slice 8 6=true := by decide +kernel
private theorem p8b7 : slice 8 7=true := by decide +kernel
private theorem p8b8 : slice 8 8=true := by decide +kernel
private theorem p8b9 : slice 8 9=true := by decide +kernel
private theorem p8b10 : slice 8 10=true := by decide +kernel
private theorem p8b11 : slice 8 11=true := by decide +kernel
private theorem p8b12 : slice 8 12=true := by decide +kernel
private theorem p8b13 : slice 8 13=true := by decide +kernel
private theorem p8b14 : slice 8 14=true := by decide +kernel
private theorem p8b15 : slice 8 15=true := by decide +kernel
private theorem p8b16 : slice 8 16=true := by decide +kernel
private theorem p8b17 : slice 8 17=true := by decide +kernel
private theorem p8b18 : slice 8 18=true := by decide +kernel
private theorem p8b19 : slice 8 19=true := by decide +kernel
private theorem p8b20 : slice 8 20=true := by decide +kernel
private theorem p8b21 : slice 8 21=true := by decide +kernel
private theorem p8b22 : slice 8 22=true := by decide +kernel
private theorem p8b23 : slice 8 23=true := by decide +kernel
private theorem p8b24 : slice 8 24=true := by decide +kernel
theorem sum8 (b : Fin 25) : slice 8 b.val=true := by
  fin_cases b
  · exact p8b0
  · exact p8b1
  · exact p8b2
  · exact p8b3
  · exact p8b4
  · exact p8b5
  · exact p8b6
  · exact p8b7
  · exact p8b8
  · exact p8b9
  · exact p8b10
  · exact p8b11
  · exact p8b12
  · exact p8b13
  · exact p8b14
  · exact p8b15
  · exact p8b16
  · exact p8b17
  · exact p8b18
  · exact p8b19
  · exact p8b20
  · exact p8b21
  · exact p8b22
  · exact p8b23
  · exact p8b24
end Conjectures.TriangleLogSaving.Jg01Data
