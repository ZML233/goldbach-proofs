import Conjectures.TriangleLogSaving.Jg01.RankLower
import Conjectures.TriangleLogSaving.Jg01.Inverse00
import Conjectures.TriangleLogSaving.Jg01.Inverse01
import Conjectures.TriangleLogSaving.Jg01.Inverse02
import Conjectures.TriangleLogSaving.Jg01.Inverse03
import Conjectures.TriangleLogSaving.Jg01.Inverse04
import Conjectures.TriangleLogSaving.Jg01.Inverse05
import Conjectures.TriangleLogSaving.Jg01.Inverse06
import Conjectures.TriangleLogSaving.Jg01.Inverse07
import Conjectures.TriangleLogSaving.Jg01.Inverse08
import Conjectures.TriangleLogSaving.Jg01.Inverse09
import Conjectures.TriangleLogSaving.Jg01.Inverse10
import Conjectures.TriangleLogSaving.Jg01.Inverse11
import Conjectures.TriangleLogSaving.Jg01.Inverse12
import Conjectures.TriangleLogSaving.Jg01.Inverse13
namespace Conjectures.TriangleLogSaving.Jg01Data
private theorem perBlock (b : Fin 14) (k : Fin 12) : ColumnWitness (Fin.ofNat 168 (12*b.val+k.val)) := by
  fin_cases b
  · exact block0 k
  · exact block1 k
  · exact block2 k
  · exact block3 k
  · exact block4 k
  · exact block5 k
  · exact block6 k
  · exact block7 k
  · exact block8 k
  · exact block9 k
  · exact block10 k
  · exact block11 k
  · exact block12 k
  · exact block13 k
theorem basis_rank : basisM.rank=168 := by
  apply basis_rank_of_cert
  intro j
  let b : Fin 14 := ⟨j.val/12,by have := j.isLt; omega⟩
  let k : Fin 12 := ⟨j.val % 12,by omega⟩
  have eq : 12*b.val+k.val=j.val := by dsimp [b,k]; omega
  simpa only [eq,Fin.ofNat_val_eq_self] using perBlock b k
end Conjectures.TriangleLogSaving.Jg01Data
