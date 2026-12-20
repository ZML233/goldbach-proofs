import Conjectures.Erdos.P114.M0097
import Conjectures.Erdos.P114.M0096
namespace EHP.Certificates.QuinticQuarter
open QuinticPaired (Band bandUnits quarter)
def cell (i : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*i)-2), min 65536 (quarter (4*(i+1))+2)⟩
def score (r y x : IntSpan) (pos first : Bool) (w : Band) : ℤ :=
  let S : ℤ := 65536
  let l : ℤ := 128*(w.lo:ℤ)
  let u : ℤ := 128*(w.hi:ℤ)
  let a := u*r.hi*y.hi*S^3
  let b := u^4*S^2
  let odd := if pos then 1728*S*r.lo*x.lo*l^3 else -(1728*S*r.hi*x.hi*u^3)
  432*S^2*(r.lo*y.lo)^2 - y.hi*S^5 -
    108*(if first then 2*a+2*b else a+4*b) - 36*S^4*u^2 - 1728*u^6 + odd
def bandsCheck (r y x : IntSpan) (pos : Bool) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev ≤ w.lo ∧ w.lo < w.hi ∧
      0 < score r y x pos true w ∧ 0 < score r y x pos false w) &&
      bandsCheck r y x pos w.hi ws
structure Column where
  sinPos : List Band
  sinNeg : List Band
  cosPos : List Band
  cosNeg : List Band
def columnUnits (c : Column) : ℕ :=
  (bandUnits c.sinPos + bandUnits c.sinNeg) + (bandUnits c.cosPos + bandUnits c.cosNeg)
def columnCheck (i j quota : ℕ) (c : Column) : Bool :=
  let r := cell i
  let y := cell j
  let x := cell (63-j)
  bandsCheck r y x true 0 c.sinPos && bandsCheck r y x false 0 c.sinNeg &&
    bandsCheck r x y true 0 c.cosPos && bandsCheck r x y false 0 c.cosNeg &&
    decide (quota ≤ columnUnits c)
def rowCheck (i quota j : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck i j quota c && rowCheck i quota (j+1) cs
inductive Row (i quota : ℕ) : Prop where
  | checked (cs : List Column) (size : cs.length = 32) (ok : rowCheck i quota 0 cs = true)
private theorem exists_column_aux {i quota k : ℕ} (cs : List Column)
    (hc : rowCheck i quota k cs = true) (j : ℕ) (hl : k ≤ j) (hu : j < k + cs.length) :
    ∃ c, columnCheck i j quota c = true := by
  induction cs generalizing k with
  | nil => simp at hu; omega
  | cons c tail ih =>
    have ok : columnCheck i k quota c = true ∧ rowCheck i quota (k+1) tail = true := by
      simpa only [rowCheck, Bool.and_eq_true] using hc
    by_cases he : j=k
    · subst j; exact ⟨c,ok.1⟩
    · exact ih ok.2 (by omega) (by simp only [List.length_cons] at hu; omega)
theorem Row.exists_column {i quota : ℕ} (row : Row i quota) (j : ℕ) (hj : j < 32) :
    ∃ c, columnCheck i j quota c = true := by
  obtain ⟨cs, size, ok⟩ := row
  exact exists_column_aux cs ok j (Nat.zero_le j) (by simpa only [Nat.zero_add,size] using hj)
end EHP.Certificates.QuinticQuarter
