import Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeDone
import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly

section
-- CoprimeCertified
open DSWStrong
namespace Score5Final


theorem coprime_all : AllShell false := by
  intro K field finite dec ψ hadd hnorm hne hodd κ hκ hκ'
  exact coprime ψ hadd hnorm hne κ hκ
theorem original_of_shared (shared:AllShell true) : Seat6DSW.ExactOriginal :=
  frozen_from_two_shell_bounds shared coprime_all
end Score5Final
end
