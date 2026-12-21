module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.BareComparison

section

public section


namespace DiameterSix
open Classical Finset Assembly LevelsSteiner LevelsMarkings
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]


abbrev BareLevels (s : Levels A B C) : Prop :=
  (∀ a : A, ∃ b, s.parent₂ b = a) ∧
  (∀ b : B, s.parent₂ b ∈ deep s → ∃ c, s.parent₃ c = b)


abbrev Shallow (s : Levels A B C) :=
  {a : A // a ∉ deep s ∧ ∃ b, s.parent₂ b = a}


abbrev WingEnd (s : Levels A B C) (a : A) :=
  {b : B // s.parent₂ b = a ∧ ∃ c, s.parent₃ c = b}

abbrev childCount (s : Levels A B C) (a : A) : ℕ :=
  Fintype.card {b : B // s.parent₂ b = a}

abbrev shallowPool (s : Levels A B C) : Multiset ℕ :=
  univ.val.map fun a : Shallow s => childCount s a.val - 1

abbrev wingPool (s : Levels A B C) (a : A) : Multiset ℕ :=
  univ.val.map fun b : WingEnd s a => s.terminalCount b.val - 1


abbrev sitePool (s : Levels A B C) (i : Fin (siteCount s)) : Multiset ℕ :=
  univ.val.map (clusterParameter s (some i))


abbrev levelsClassifiedTop (s : Levels A B C) := StarBlocks.classifiedTop (sitePool s)

end
end DiameterSix
end
end
