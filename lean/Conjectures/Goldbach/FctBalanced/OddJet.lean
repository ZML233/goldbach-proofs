import Conjectures.Goldbach.FctBalanced.Differential
import Conjectures.Goldbach.FctBalanced.OddMap

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {r : PadicAlgCl p} {u z : ℝ}

lemma jet_D (j : Jet p) (hr : VBound p r 0)
    : j.Proxy (D r) ((D' r : PadicAlgCl p) * j.D r) (0) := by
  have h := j.proxy hr
  have hh := ((constant j 2).mul (h.pow 2)).mono (show 0 ≤ _ by simp)
    |>.sub (((constant j 6).mul h).mono (show 0 ≤ _ by simp))
    |>.add ((constant j 3).mono (show 0 ≤ _ by simp))
  convert hh using 1 <;>
    norm_num [D,D',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_R (j : Jet p) (hr : VBound p r 0)
    : j.Proxy (R r) ((R' r : PadicAlgCl p) * j.D r) (0) := by
  have h := j.proxy hr
  have hh := ((constant j 4).mul (h.pow 5)).mono (show 0 ≤ _ by simp)
    |>.sub (((constant j 20).mul (h.pow 4)).mono (show 0 ≤ _ by simp))
    |>.add (((constant j 40).mul (h.pow 3)).mono (show 0 ≤ _ by simp))
    |>.sub (((constant j 40).mul (h.pow 2)).mono (show 0 ≤ _ by simp))
    |>.add (((constant j 21).mul h).mono (show 0 ≤ _ by simp))
    |>.sub ((constant j 5).mono (show 0 ≤ _ by simp))
  convert hh using 1 <;>
    norm_num [R,R',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_Q (j : Jet p) (hr : VBound p r u)
    (hu : 0 ≤ u) (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (he : u ≤ 2/3*z)
    : j.Proxy (Q r) ((Q' r : PadicAlgCl p) * j.D r) (9/2*u) := by
  have h := j.proxy hr
  have hh := (((constant j 16).mul (h.pow 6)).mono (show 9/2*u ≤ _ by push_cast; linarith)).neg
    |>.add (((scaled_const (q:=3) j 36 1 4 h3 hz (by decide)).mul (h.pow 5)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 36 1 4 h3 hz (by decide)).mul (h.pow 4)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 216 2 8 h3 hz (by decide)).mul (h.pow 3)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 324 3 4 h3 hz (by decide)).mul (h.pow 2)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 243 4 1 h3 hz (by decide)).mul h).mono (show 9/2*u ≤ _ by linarith))
    |>.add ((scaled_const (q:=3) j 81 3 1 h3 hz (by decide)).mono (show 9/2*u ≤ _ by push_cast; linarith))
  convert hh using 1 <;>
    norm_num [Q,Q',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_P (j : Jet p) (hr : VBound p r u)
    (hu : 0 ≤ u) (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (he : u ≤ 2/3*z)
    : j.Proxy (P r) ((P' r : PadicAlgCl p) * j.D r) (9*u) := by
  have h := j.proxy hr
  have hh := ((constant j 64).mul (h.pow 12)).mono (show 9*u ≤ _ by push_cast; linarith)
    |>.add (((constant j 896).mul (h.pow 11)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((constant j 10752).mul (h.pow 10)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((constant j 48320).mul (h.pow 9)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 130032 2 4816 h3 hz (by decide)).mul (h.pow 8)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 247104 2 9152 h3 hz (by decide)).mul (h.pow 7)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 362880 3 4480 h3 hz (by decide)).mul (h.pow 6)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 427680 4 1760 h3 hz (by decide)).mul (h.pow 5)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 399492 5 548 h3 hz (by decide)).mul (h.pow 4)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 281880 4 1160 h3 hz (by decide)).mul (h.pow 3)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 139968 6 64 h3 hz (by decide)).mul (h.pow 2)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 43740 6 20 h3 hz (by decide)).mul h).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub ((scaled_const (q:=3) j 6561 7 1 h3 hz (by decide)).mono (show 9*u ≤ _ by push_cast; linarith))
  convert hh using 1 <;>
    norm_num [P,P',PadicComplex.coe_eq,map_ofNat]
  ring

end SquareProfile.Odd
end
