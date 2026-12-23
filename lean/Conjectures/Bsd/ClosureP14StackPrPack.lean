import Mathlib
import Conjectures.Bsd.ClosureExportRadcomCatStackA

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomCatStackA.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC03.Sheet.Stack.pr_pack.

theorem Conjectures.Bsd.ClosureP14StackPrPack : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι) (i : ι) (x : ι → C.El), (s.pr i).run (s.pack x) = (s.part i).id.run (x i)) := by
  exact @Conjectures.Bsd.SeedC03.Sheet.Stack.pr_pack
