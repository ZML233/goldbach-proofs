import Conjectures.TriangleLogSaving.Jg01.CoordData
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem p5b0 : slice 5 0=true := by decide +kernel
private theorem p5b1 : slice 5 1=true := by decide +kernel
private theorem p5b2 : slice 5 2=true := by decide +kernel
private theorem p5b3 : slice 5 3=true := by decide +kernel
private theorem p5b4 : slice 5 4=true := by decide +kernel
private theorem p5b5 : slice 5 5=true := by decide +kernel
private theorem p5b6 : slice 5 6=true := by decide +kernel
private theorem p5b7 : slice 5 7=true := by decide +kernel
private theorem p5b8 : slice 5 8=true := by decide +kernel
private theorem p5b9 : slice 5 9=true := by decide +kernel
private theorem p5b10 : slice 5 10=true := by decide +kernel
private theorem p5b11 : slice 5 11=true := by decide +kernel
private theorem p5b12 : slice 5 12=true := by decide +kernel
private theorem p5b13 : slice 5 13=true := by decide +kernel
private theorem p5b14 : slice 5 14=true := by decide +kernel
private theorem p5b15 : slice 5 15=true := by decide +kernel
private theorem p5b16 : slice 5 16=true := by decide +kernel
private theorem p5b17 : slice 5 17=true := by decide +kernel
private theorem p5b18 : slice 5 18=true := by decide +kernel
private theorem p5b19 : slice 5 19=true := by decide +kernel
private theorem p5b20 : slice 5 20=true := by decide +kernel
private theorem p5b21 : slice 5 21=true := by decide +kernel
private theorem p5b22 : slice 5 22=true := by decide +kernel
private theorem p5b23 : slice 5 23=true := by decide +kernel
private theorem p5b24 : slice 5 24=true := by decide +kernel
theorem sum5 (b : Fin 25) : slice 5 b.val=true := by
  fin_cases b
  · exact p5b0
  · exact p5b1
  · exact p5b2
  · exact p5b3
  · exact p5b4
  · exact p5b5
  · exact p5b6
  · exact p5b7
  · exact p5b8
  · exact p5b9
  · exact p5b10
  · exact p5b11
  · exact p5b12
  · exact p5b13
  · exact p5b14
  · exact p5b15
  · exact p5b16
  · exact p5b17
  · exact p5b18
  · exact p5b19
  · exact p5b20
  · exact p5b21
  · exact p5b22
  · exact p5b23
  · exact p5b24
end Conjectures.TriangleLogSaving.Jg01Data
