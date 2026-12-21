import Conjectures.ArxivProblems.KendallPerfect.P13Terms

noncomputable section
namespace Kendall.Weights.Case13
theorem part0 : passes 12 shield ops census branch19 (1184433058479035902482856:ℤ) = true := by decide +kernel
theorem part1 : passes 12 shield ops census branch26 (-162422681564767755:ℤ) = true := by decide +kernel
theorem partfork27 : passes 12 shield ops census fork27 (1184432896056354337727288:ℤ) = true :=
  attach (k:=15357) (v:=val27) (r:=(12187:ℤ)) part0 part1 (by decide +kernel) (by decide +kernel)

end Kendall.Weights.Case13
