import Conjectures.Oeis.Sun24ExceptionalSet11Part16.ConeStepanov
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.ConeSections
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.ConeBoxes

namespace S24Cone

theorem prime_sections : Local := by
  obtain ⟨M,hM,hs⟩ := SJ.estimate
  exact local_of_geo hM hs

end S24Cone
