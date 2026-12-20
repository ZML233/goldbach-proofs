import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Bands
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Scales
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Windows
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Finish
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Ladder
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Realize
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Eligible
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Ghost
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Matching
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Small
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Middle

namespace Drift
open Filter

/-- Use the same parameter at all stages of the construction. The mean
    square estimate for prime progressions is supplied by Q17 at the entry. -/
theorem solution (hm : Windows.Moment) : ¬ Frozen := by
  have hn : ∀ᶠ _t : ℕ in atTop, ¬ Frozen := by
    filter_upwards [Windows.supply hm, Geom.scales, Small.many, Middle.eventually_supply,
      eligible, Matching.eventual_match, selectable, realize, ladder, finish] with
      t hw hg hs hmid he hmch hsel hr hl hf
    obtain ⟨X, C, h⟩ := hg hw
    exact hf hr (hl (Geom.bands h) (he hs hmid) (hsel hmch))
  exact hn.exists.choose_spec

end Drift
