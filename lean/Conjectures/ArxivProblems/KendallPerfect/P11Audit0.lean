import Conjectures.ArxivProblems.KendallPerfect.P11Terms

noncomputable section
namespace Kendall.Weights.Case11
theorem part0 : passes 10 shield ops census branch11 (80336593846940870063:ℤ) = true := by decide +kernel
theorem part1 : passes 10 shield ops census branch22 (-28359561016795:ℤ) = true := by decide +kernel
theorem partfork23 : passes 10 shield ops census fork23 (80336565487379853334:ℤ) = true :=
  attach (k:=4030) (v:=val23) (r:=(66:ℤ)) part0 part1 (by decide +kernel) (by decide +kernel)

end Kendall.Weights.Case11
