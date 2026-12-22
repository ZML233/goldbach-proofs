import Conjectures.Goldbach.FerrLagBalancedClass.ParityData
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ResidueIndex

/- The cyclic multiplication and divisor checks adapt the register construction
   in RedTeamBLinnikFiveShortFirstMoment.ROrbitHead (Goldbach Proofs,
   Apache 2.0). Here two registers have different sets of exponents. -/
namespace LagBalanced.Cert
open GBLin.AliasPack Finset

def useRow (q : ℕ) := good q && q % 3 != 0
def period (q : ℕ) := ord q / Nat.gcd (ord q) 2
def values (q r : ℕ) := (List.range (period q)).map (fun i => (2^r * 4^i) % q)
def base : ℕ := 2^40
def digits (l : List ℕ) := (l.map fun x => base^x).sum
def times (q u v : ℕ) := (u*v) % (base^q-1)
def bits (q : ℕ) (l : List ℕ) :=
  times q (digits l) (digits (l.map fun x => (q-x) % q))

def combine (q : ℕ) : ℕ × ℕ :=
  let x := bits q (values q 0)
  let y := bits q (values q 1)
  (times q x y % base, times q x (times q x x) % base)

def divisorSum (D f : ℕ → ℕ) (j q : ℕ) :=
  ((divs q).map fun d => (D q / D d)^j * f d).sum

def valid (q : ℕ) : Bool :=
  if useRow q then
    (q == divisorSum ord binary 1 q) && (q == divisorSum period quartic 1 q) &&
    (if period q ≤ 80 then
      let z := combine q
      (q*z.1 == divisorSum period mixed 4 q) && (q*z.2 == divisorSum period pureSix 6 q)
    else true)
  else true

def sectionOk (a : ℕ) := (List.range 128).all (fun b => valid (128*a+b))
def batchOk (k : ℕ) := (List.range 8).all (fun a => sectionOk (8*k+a))

def scale : ℕ := 10^12
def floorK (q : ℕ) :=
  27 * scale * (2 * binary q * period q + quartic q * ord q) /
    (20 * (tot q)^2 * ord q * period q)
def ceilX (q : ℕ) :=
  let e := period q
  if e ≤ 80 then ((mixed q * e^2 + pureSix q)*scale) / ((tot q)^2 * e^6) + 1
  else q^2 * (e^2 + q) * scale / (e^5 * (tot q)^2) + 1
def saving (q : ℕ) :=
  if q = 1 then 0 else floorK q - ceilX q

def listSum (f : ℕ → ℕ) (n : ℕ) := ((List.range n).map f).sum
def tally (f : ℕ → ℕ) :=
  listSum (fun i => listSum (fun j =>
    if useRow (128*i+j) then f (128*i+j) else 0) 128) 64


private theorem listSum_eq (f : ℕ → ℕ) (n : ℕ) :
    listSum f n = ∑ i ∈ range n, f i := by
  rw [listSum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem blockSum (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range 128, f (128 * i + j)) = ∑ q ∈ range (128 * m), f q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem tally_eq (f : ℕ → ℕ) :
    tally f = ∑ q ∈ (range 8192).filter (fun q => useRow q), f q := by
  unfold tally
  simp_rw [listSum_eq]
  rw [sum_filter]
  exact blockSum (fun q => if useRow q then f q else 0) 64

set_option maxHeartbeats 4000000 in
theorem saving_total : tally saving = 472418762144 := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk0 : batchOk 0 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk1 : batchOk 1 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk2 : batchOk 2 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk3 : batchOk 3 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk4 : batchOk 4 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk5 : batchOk 5 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk6 : batchOk 6 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem chunk7 : batchOk 7 = true := by decide +kernel

private theorem chunks (i : ℕ) (hi : i < 8) : batchOk i = true := by
  interval_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7

theorem checked {q : ℕ} (hq : q < 8192) : valid q = true := by
  have hs := List.all_eq_true.mp (chunks (q / 128 / 8) (by omega))
    (q / 128 % 8) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at hs
  have hc := List.all_eq_true.mp hs (q % 128) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using hc
end LagBalanced.Cert
