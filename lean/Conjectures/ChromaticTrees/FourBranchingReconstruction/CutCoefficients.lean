import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutEndpoints

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

open FourHub
variable {m i j b : ℕ} {d : Data}

def score1 (m z : ℕ) (T : Uni) := T.coeff z - T.coeff (m-z)
def score2 (m b z : ℕ) (T J : Uni) := J.coeff z + (b+1 : ℂ)*T.coeff z + J.coeff (m-z)

theorem score1_add (m z : ℕ) (T F : Uni) :
    score1 m z (T+F) = score1 m z T + score1 m z F := by
  simp only [score1,coeff_add]
  ring

theorem score2_add (m b z : ℕ) (T F J K : Uni) :
    score2 m b z (T+F) (J+K) = score2 m b z T J + score2 m b z F K := by
  simp only [score2,coeff_add]
  ring

private theorem atom_as (z i : ℕ) (a : ℤ) :
    (atom z i a : ℂ) = (a:ℂ)*(u^i).coeff z := by
  by_cases e : z = i <;> simp [atom,u,coeff_X_pow,e]

private theorem rev (hz : k ≤ m) (hi : i ≤ m) :
    (u^(m-i)).coeff (m-k) = (u^i).coeff k := by
  simp only [u,coeff_X_pow,show m-k = m-i ↔ k=i by omega]

theorem packet_first (hz : k ≤ m) (hi : i ≤ m) (hj : j ≤ m) (l : ℕ) :
    (pair1 m k i j l : ℂ) = score1 m k (pktT m i j l) := by
  simp only [pair1,entry1,Int.cast_add,Int.cast_sub,atom_as,Int.cast_one,score1,pktT,coeff_sub,
    rev hz hi,rev hz hj]
  ring

theorem packet_second (hz : k ≤ m) (hi : i ≤ m) (hj : j ≤ m) (b l : ℕ) :
    (pair2 m b k i j l : ℂ) = score2 m b k (pktT m i j l) (pktJ m i j l) := by
  simp only [pair2,entry2,Int.cast_add,Int.cast_sub,atom_as,Int.cast_one,Int.cast_natCast,
    score2,pktT,pktJ,add_mul,one_mul,coeff_sub,coeff_add,coeff_natCast_mul,
    rev hz hi,rev hz hj]
  ring

theorem trunk_first (a : fits n d) (hz : k ≤ n) :
    (first n d k : ℂ) = score1 (n+1) k (trunkT n d) := by
  have q := across_eq a (fun i j l => (pair1 (n+1) k i j l : ℂ))
    (fun i j l => score1 (n+1) k (pktT (n+1) i j l))
    (fun i j l _ hij hj => packet_first (by omega) (by omega) (by omega) l)
  simpa only [first,trunkT,across,Int.cast_add,score1_add] using q

theorem trunk_second (a : fits n d) (hz : k ≤ n) :
    (second n d k : ℂ) = score2 (n+1) (arms d).card k (trunkT n d) (trunkJ n d) := by
  have q := across_eq a (fun i j l => (pair2 (n+1) (arms d).card k i j l : ℂ))
    (fun i j l => score2 (n+1) (arms d).card k (pktT (n+1) i j l) (pktJ (n+1) i j l))
    (fun i j l _ hij hj => packet_second (by omega) (by omega) (by omega) (arms d).card l)
  simpa only [second,trunkT,trunkJ,across,Int.cast_add,score2_add] using q

end FourCuts
end
