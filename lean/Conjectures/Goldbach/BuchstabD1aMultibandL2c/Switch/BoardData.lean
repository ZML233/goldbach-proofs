import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Board

/- The point table stores the column slot, geometric mean, numerators
   and denominator in one record. Only nontrivial triangular bases are
   stored, and their diagonal extensions are reconstructed on demand.
   The checker verifies the decoded data against the actual rows. -/
noncomputable section
namespace EXBrick.SW613.Cones

abbrev BoardCode := ℕ × ℕ × ℕ × ℕ

namespace BoardStream

def bits (x offset width : ℕ) : ℕ :=
  (x >>> offset) &&& ((1 <<< width) - 1)

def expand (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => expand w k (x >>> w) * B + (x &&& ((1 <<< w)-1))

def atVertex (n ps i : ℕ) : ℕ :=
  bits ps (12 + (61 + 27*n)*i) (61 + 27*n)

def basis (n hs slot : ℕ) : ℕ :=
  hs >>> ((slot-1)*(10 + 5*n*(n+3)))

def column (n h j : ℕ) : ℕ :=
  let part := bits h (10 + 5*j*(j+3)) (10*(j+2))
  expand 10 (j+1) part <<< (72 * (n-(j+1)))

def terms : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, x =>
    let k := bits x 5 10
    if k = 0 then [] else (x &&& 31, k) :: terms n (x >>> 15)

def mix (n x : ℕ) : Mix :=
  ⟨x &&& 1023, terms n (x >>> 10)⟩

end BoardStream

open BoardStream

def decodeBoard (n : ℕ) (rs : List Row) (code : BoardCode) : Board :=
  let v := code.1 &&& 4095
  let recd := atVertex n code.1
  let slot := fun i => recd i &&& 1023
  let baseAt := fun i => basis n code.2.2.1 (slot i)
  { m := rs.length
    v := v
    row := fun j => rs[j]?.getD ⟨0,0⟩
    p := fun i => expand 27 n (recd i >>> 51)
    root := fun i => bits (recd i) 10 41
    index := fun i => if slot i = 0 then 1 else baseAt i &&& 1023
    cols := fun i => column n (baseAt i)
    inc := fun r => bits code.2.1 (r*v) v }

def decodeBounded (n _m : ℕ) (code : BoardCode) : ℕ → Mix :=
  fun i => mix n (code.2.2.2 >>> (10 + (10 + 15*n)*i))

def decodeForbidden (n m : ℕ) (code : BoardCode) : List (ℕ × Mix) :=
  let table := code.2.2.2
  let w := 10 + 15*n
  (List.range (table &&& 1023)).map fun i =>
    let z := table >>> (10 + (n+1)*w + (m+w)*i)
    (z &&& ((1 <<< m)-1), mix n (z >>> m))

theorem decode_rows {n : ℕ} {rs : List Row} {code : BoardCode} {j : ℕ}
    (hj : j ∈ (decodeBoard n rs code).ids) :
    (decodeBoard n rs code).row j ∈ rs := by
  have h : j < rs.length := Finset.mem_range.mp hj
  change rs[j]?.getD ⟨0,0⟩ ∈ rs
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

end EXBrick.SW613.Cones
