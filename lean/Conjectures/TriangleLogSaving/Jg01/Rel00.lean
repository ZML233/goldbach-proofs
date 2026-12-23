import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p0b0 : slice 0 0=true := by decide +kernel
private theorem p0b1 : slice 0 1=true := by decide +kernel
private theorem p0b2 : slice 0 2=true := by decide +kernel
private theorem p0b3 : slice 0 3=true := by decide +kernel
private theorem p0b4 : slice 0 4=true := by decide +kernel
private theorem p0b5 : slice 0 5=true := by decide +kernel
private theorem p0b6 : slice 0 6=true := by decide +kernel
private theorem p0b7 : slice 0 7=true := by decide +kernel
private theorem p0b8 : slice 0 8=true := by decide +kernel
private theorem p0b9 : slice 0 9=true := by decide +kernel
private theorem p0b10 : slice 0 10=true := by decide +kernel
private theorem p0b11 : slice 0 11=true := by decide +kernel
private theorem p0b12 : slice 0 12=true := by decide +kernel
private theorem p0b13 : slice 0 13=true := by decide +kernel
private theorem p0b14 : slice 0 14=true := by decide +kernel
private theorem p0b15 : slice 0 15=true := by decide +kernel
private theorem p0b16 : slice 0 16=true := by decide +kernel
private theorem p0b17 : slice 0 17=true := by decide +kernel
private theorem p0b18 : slice 0 18=true := by decide +kernel
private theorem p0b19 : slice 0 19=true := by decide +kernel
private theorem p0b20 : slice 0 20=true := by decide +kernel
private theorem p0b21 : slice 0 21=true := by decide +kernel
private theorem p0b22 : slice 0 22=true := by decide +kernel
private theorem p0b23 : slice 0 23=true := by decide +kernel
private theorem p0b24 : slice 0 24=true := by decide +kernel
theorem sum0 (b : Fin 25) : slice 0 b.val=true := by
  fin_cases b
  · exact p0b0
  · exact p0b1
  · exact p0b2
  · exact p0b3
  · exact p0b4
  · exact p0b5
  · exact p0b6
  · exact p0b7
  · exact p0b8
  · exact p0b9
  · exact p0b10
  · exact p0b11
  · exact p0b12
  · exact p0b13
  · exact p0b14
  · exact p0b15
  · exact p0b16
  · exact p0b17
  · exact p0b18
  · exact p0b19
  · exact p0b20
  · exact p0b21
  · exact p0b22
  · exact p0b23
  · exact p0b24
end Conjectures.TriangleLogSaving.Jg01Data
