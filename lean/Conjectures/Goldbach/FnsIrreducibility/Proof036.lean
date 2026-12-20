import Conjectures.Goldbach.FnsIrreducibility.Proof034
import Conjectures.Goldbach.FnsIrreducibility.Proof035
import Conjectures.Goldbach.FnsIrreducibility.RowsAt103
import Conjectures.Goldbach.FnsIrreducibility.RowsAt109
import Conjectures.Goldbach.FnsIrreducibility.RowsAt37
import Conjectures.Goldbach.FnsIrreducibility.RowsAt61
import Conjectures.Goldbach.FnsIrreducibility.RowsAt73
import Conjectures.Goldbach.FnsIrreducibility.RowsAt79
import Conjectures.Goldbach.FnsIrreducibility.RowsAt97

namespace FNSBridge.P17
open Mazur9

theorem modulo103 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 103 rs103 c := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  exact diagonal hs he (q := 103) (by decide) 17 _ (by decide)
    rows103.1 rows103.2.1 rows103.2.2.1 rows103.2.2.2

theorem modulo109 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 109 rs109 c := by
  let : Fact (Nat.Prime 109) := ⟨by decide⟩
  exact diagonal hs he (q := 109) (by decide) 18 _ (by decide)
    rows109.1 rows109.2.1 rows109.2.2.1 rows109.2.2.2

theorem modulo11 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 11 rs11 c := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact diagonal hs he (q := 11) (by decide) 5 _ (by decide)
    rows11.1 rows11.2.1 rows11.2.2.1 rows11.2.2.2

theorem modulo13 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 13 rs13 c := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact diagonal hs he (q := 13) (by decide) 2 _ (by decide)
    rows13.1 rows13.2.1 rows13.2.2.1 rows13.2.2.2

theorem modulo19 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 19 rs19 c := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact diagonal hs he (q := 19) (by decide) 3 _ (by decide)
    rows19.1 rows19.2.1 rows19.2.2.1 rows19.2.2.2

theorem modulo23 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 23 rs23 c := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact diagonal hs he (q := 23) (by decide) 11 _ (by decide)
    rows23.1 rows23.2.1 rows23.2.2.1 rows23.2.2.2

theorem modulo29 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 29 rs29 c := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact diagonal hs he (q := 29) (by decide) 14 _ (by decide)
    rows29.1 rows29.2.1 rows29.2.2.1 rows29.2.2.2

theorem modulo31 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 31 rs31 c := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact diagonal hs he (q := 31) (by decide) 5 _ (by decide)
    rows31.1 rows31.2.1 rows31.2.2.1 rows31.2.2.2

theorem modulo37 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 37 rs37 c := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact diagonal hs he (q := 37) (by decide) 6 _ (by decide)
    rows37.1 rows37.2.1 rows37.2.2.1 rows37.2.2.2

theorem modulo47 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 47 rs47 c := by
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact diagonal hs he (q := 47) (by decide) 23 _ (by decide)
    rows47.1 rows47.2.1 rows47.2.2.1 rows47.2.2.2

theorem modulo61 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 61 rs61 c := by
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  exact diagonal hs he (q := 61) (by decide) 10 _ (by decide)
    rows61.1 rows61.2.1 rows61.2.2.1 rows61.2.2.2

theorem modulo67 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 67 rs67 c := by
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact diagonal hs he (q := 67) (by decide) 11 _ (by decide)
    rows67.1 rows67.2.1 rows67.2.2.1 rows67.2.2.2

theorem modulo73 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 73 rs73 c := by
  let : Fact (Nat.Prime 73) := ⟨by decide⟩
  exact diagonal hs he (q := 73) (by decide) 12 _ (by decide)
    rows73.1 rows73.2.1 rows73.2.2.1 rows73.2.2.2

theorem modulo79 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 79 rs79 c := by
  let : Fact (Nat.Prime 79) := ⟨by decide⟩
  exact diagonal hs he (q := 79) (by decide) 13 _ (by decide)
    rows79.1 rows79.2.1 rows79.2.2.1 rows79.2.2.2

theorem modulo97 {a b c : ℤ} (hs : Survivor 17 a b c) (he : a^2+b^3=c^17) :
    Allowed 97 rs97 c := by
  let : Fact (Nat.Prime 97) := ⟨by decide⟩
  exact diagonal hs he (q := 97) (by decide) 16 _ (by decide)
    rows97.1 rows97.2.1 rows97.2.2.1 rows97.2.2.2

end FNSBridge.P17

/- Eliminate17 -/
section
namespace FNSBridge.P17
open Mazur9

set_option maxHeartbeats 3000000 in
theorem eliminate {a b c : ℤ} {n : ℕ} (hu : Survivor 17 a b c)
    (he : a^2+b^3=c^17) (hc : c = 3570 * ((n:ℤ) - 200070))
    (hn : n < 400140) (hr : inRange n = true) : c = 0 := by
  have h13 := slot_of_allowed bits13 (rs := rs13) (q := 13) (by decide +kernel) hc (modulo13 hu he)
  have h19 := slot_of_allowed bits19 (rs := rs19) (q := 19) (by decide +kernel) hc (modulo19 hu he)
  have h31 := slot_of_allowed bits31 (rs := rs31) (q := 31) (by decide +kernel) hc (modulo31 hu he)
  have h37 := slot_of_allowed bits37 (rs := rs37) (q := 37) (by decide +kernel) hc (modulo37 hu he)
  have h67 := slot_of_allowed bits67 (rs := rs67) (q := 67) (by decide +kernel) hc (modulo67 hu he)
  have h11 := slot_of_allowed bits11 (rs := rs11) (q := 11) (by decide +kernel) hc (modulo11 hu he)
  have h23 := slot_of_allowed bits23 (rs := rs23) (q := 23) (by decide +kernel) hc (modulo23 hu he)
  have h29 := slot_of_allowed bits29 (rs := rs29) (q := 29) (by decide +kernel) hc (modulo29 hu he)
  have h47 := slot_of_allowed bits47 (rs := rs47) (q := 47) (by decide +kernel) hc (modulo47 hu he)
  have h109 := slot_of_allowed bits109 (rs := rs109) (q := 109) (by decide +kernel) hc (modulo109 hu he)
  have h61 := slot_of_allowed bits61 (rs := rs61) (q := 61) (by decide +kernel) hc (modulo61 hu he)
  have h73 := slot_of_allowed bits73 (rs := rs73) (q := 73) (by decide +kernel) hc (modulo73 hu he)
  have h79 := slot_of_allowed bits79 (rs := rs79) (q := 79) (by decide +kernel) hc (modulo79 hu he)
  have h97 := slot_of_allowed bits97 (rs := rs97) (q := 97) (by decide +kernel) hc (modulo97 hu he)
  have h103 := slot_of_allowed bits103 (rs := rs103) (q := 103) (by decide +kernel) hc (modulo103 hu he)
  have hzero : n = 200070 := by
    apply finish hn h13 h19
    simp only [sieve,hr,h31,h37,h67,h11,h23,h29,h47,h109,h61,h73,h79,h97,h103,Bool.and_self]
  rw [hc,hzero]
  norm_num

end FNSBridge.P17
end
