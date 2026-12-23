import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p4b0 : slice 4 0=true := by decide +kernel
private theorem p4b1 : slice 4 1=true := by decide +kernel
private theorem p4b2 : slice 4 2=true := by decide +kernel
private theorem p4b3 : slice 4 3=true := by decide +kernel
private theorem p4b4 : slice 4 4=true := by decide +kernel
private theorem p4b5 : slice 4 5=true := by decide +kernel
private theorem p4b6 : slice 4 6=true := by decide +kernel
private theorem p4b7 : slice 4 7=true := by decide +kernel
private theorem p4b8 : slice 4 8=true := by decide +kernel
private theorem p4b9 : slice 4 9=true := by decide +kernel
private theorem p4b10 : slice 4 10=true := by decide +kernel
private theorem p4b11 : slice 4 11=true := by decide +kernel
private theorem p4b12 : slice 4 12=true := by decide +kernel
private theorem p4b13 : slice 4 13=true := by decide +kernel
private theorem p4b14 : slice 4 14=true := by decide +kernel
private theorem p4b15 : slice 4 15=true := by decide +kernel
private theorem p4b16 : slice 4 16=true := by decide +kernel
private theorem p4b17 : slice 4 17=true := by decide +kernel
private theorem p4b18 : slice 4 18=true := by decide +kernel
private theorem p4b19 : slice 4 19=true := by decide +kernel
private theorem p4b20 : slice 4 20=true := by decide +kernel
private theorem p4b21 : slice 4 21=true := by decide +kernel
private theorem p4b22 : slice 4 22=true := by decide +kernel
private theorem p4b23 : slice 4 23=true := by decide +kernel
private theorem p4b24 : slice 4 24=true := by decide +kernel
theorem sum4 (b : Fin 25) : slice 4 b.val=true := by
  fin_cases b
  · exact p4b0
  · exact p4b1
  · exact p4b2
  · exact p4b3
  · exact p4b4
  · exact p4b5
  · exact p4b6
  · exact p4b7
  · exact p4b8
  · exact p4b9
  · exact p4b10
  · exact p4b11
  · exact p4b12
  · exact p4b13
  · exact p4b14
  · exact p4b15
  · exact p4b16
  · exact p4b17
  · exact p4b18
  · exact p4b19
  · exact p4b20
  · exact p4b21
  · exact p4b22
  · exact p4b23
  · exact p4b24
end Conjectures.TriangleLogSaving.Jg01Data
