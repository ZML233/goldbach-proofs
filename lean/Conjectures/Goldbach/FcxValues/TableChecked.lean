import Conjectures.Goldbach.FcxValues.TableSort
import Conjectures.Goldbach.FcxValues.Test23
import Conjectures.Goldbach.FcxValues.Test24ff
import Conjectures.Goldbach.FcxValues.Test24ft
import Conjectures.Goldbach.FcxValues.Test24tf
import Conjectures.Goldbach.FcxValues.Test25
import Conjectures.Goldbach.FcxValues.Test26
import Conjectures.Goldbach.FcxValues.Test27
import Conjectures.Goldbach.FcxValues.Test28

/-
SPDX-License-Identifier: Apache-2.0
Assemble the intervals and the three orders of each signature.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

theorem Cert24ff : run 2 4 false false (pool 4) = true :=
  run_join Cert24ff0 (run_join Cert24ff1 Cert24ff2)
theorem Cert24tf : run 2 4 true false (pool 4) = true :=
  run_join Cert24tf0 (run_join Cert24tf1 Cert24tf2)
theorem Cert24ft : run 2 4 false true (pool 4) = true :=
  run_join Cert24ft0 (run_join Cert24ft1 Cert24ft2)
theorem checked : suite := by
  intro p q hp hp' hq hq'
  interval_cases p; interval_cases q
  · exact ⟨Cert23ff, Cert23tf, Cert23ft⟩
  · exact ⟨Cert24ff, Cert24tf, Cert24ft⟩
  · exact ⟨Cert25ff, Cert25tf, Cert25ft⟩
  · exact ⟨Cert26ff, Cert26tf, Cert26ft⟩
  · exact ⟨Cert27ff, Cert27tf, Cert27ft⟩
  · exact ⟨Cert28ff, Cert28tf, Cert28ft⟩

end ValueCheck
