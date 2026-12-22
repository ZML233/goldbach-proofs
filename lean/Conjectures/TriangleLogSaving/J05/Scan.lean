import Conjectures.TriangleLogSaving.J05.Graph

namespace JFive

def scan : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0,z,_ => z == 0
  | k+1,z,f => if z = 0 then true else
    f z.log2 && scan k (z ^^^ (2^z.log2)) f

lemma scan_true {k z i : ℕ} {f : ℕ → Bool} (h : scan k z f = true)
    (b : z.testBit i = true) : f i = true := by
  induction k generalizing z with
  | zero =>
    have e : z = 0 := by simpa [scan] using h
    simp [e] at b
  | succ k ih =>
    by_cases hz : z = 0
    · simp [hz] at b
    rw [scan,ite_eq_right hz,Bool.and_eq_true] at h
    by_cases hi : z.log2 = i
    · exact hi ▸ h.1
    apply ih h.2
    simp [Nat.testBit_xor,b,hi]

def connectB (x : ℕ) := (col x).all fun i => (col x).all fun j =>
  par i == par j || (edges (kind i)).testBit (kind j)

def noFourB (i : ℕ) :=
  let mask := (2:ℕ)^179 - 1
  let s := edges i &&& mask
  scan 179 s fun j =>
    let u := s &&& edges j
    scan 179 u fun k => u &&& edges k == 0

lemma cliqueCheck {i j k l} (h : noFourB i = true)
    (hj : j < 179) (hk : k < 179) (hl : l < 179)
    (ij : (edges i).testBit j = true) (ik : (edges i).testBit k = true)
    (il : (edges i).testBit l = true) (jk : (edges j).testBit k = true)
    (jl : (edges j).testBit l = true) (kl : (edges k).testBit l = true) : False := by
  unfold noFourB at h
  have a := scan_true h (i:=j) (by rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one];simp [ij,hj])
  have b := scan_true a (i:=k) (by rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one]; simp [ik,jk,hk])
  have t := congrArg (fun z : ℕ => z.testBit l) (beq_iff_eq.mp b)
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,il,jl,kl,decide_eq_true hl] at t
  simp at t

end JFive
