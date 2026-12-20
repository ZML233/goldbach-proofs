import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Board
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Start
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Mark
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.SevenRows

/- SPDX-License-Identifier: Apache-2.0
The low 23 bits select an assignment. Its affine tests are fixed by the
assignment alone. Each test carries a positive scale and a short list of
nonnegative multipliers of the rows already imposed on the cell.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
namespace Fit

def terms : ℕ → ℕ → List (ℕ × ℕ)
  | 0,_ => []
  | k+1,z => (z &&& 63,(z >>> 6) &&& 255) :: terms k (z >>> 14)

def size (z : ℕ) := (z >>> 8) &&& 7

def mix (z : ℕ) : Mix := ⟨z &&& 255,terms (size z) (z >>> 11)⟩

def rest (z : ℕ) := z >>> (11 + 14 * size z)

def check (n : ℕ) (rs : List Row) : List Row → ℕ → Bool
  | [],_ => true
  | r::l,z => (mix z).proves n rs.length (fun i => rs[i]?.getD unitRow) r &&
      check n rs l (rest z)

theorem check_sound {n : ℕ} {rs l : List Row} {z : ℕ} {X : Fin n → ℝ}
    (h : check n rs l z = true) (hs : ∀ r ∈ rs, 0 ≤ r.eval X) :
    ∀ r ∈ l, 0 ≤ r.eval X := by
  induction l generalizing z with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    refine List.forall_mem_cons.mpr ⟨Mix.proves_sound hr ?_,ih hl⟩
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    exact hs _ (List.getElem_mem hi)

end Fit

def fitOK (n lo hi : ℕ) (rs : List Row) (code : ℕ) : Bool :=
  if n = 7 then Fit.check n rs (sevenRows (code &&& 7)) (code >>> 23)
  else decide (n = 3 ∨ n = 5) &&
    Fit.check n rs (markRows n lo hi (code &&& 7) ((code >>> 3) &&& 1023)
      ((code >>> 13) &&& 1023)) (code >>> 23)

theorem fitOK_sound {n lo hi : ℕ} {rs : List Row} {code : ℕ}
    (h : fitOK n lo hi rs code = true) : Cover n lo hi rs 0 := by
  refine ⟨[],by simp,by simp,?_⟩
  intro ν u X t hw hs
  obtain ⟨hν,hν',hlo,hhi,ht,hx,hbad⟩ := hw
  exfalso
  apply hbad
  unfold fitOK at h
  split at h
  · subst n
    exact sevenRows_fits hν hν' ht hx (Fit.check_sound h hs)
  obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp h
  exact markRows_fits (of_decide_eq_true hn) hν hν' hlo hhi ht hx (Fit.check_sound hr hs)

end EXBrick.SW613.Cones
end
