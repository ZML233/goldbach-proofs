import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Reduction
/-
SPDX-License-Identifier: Apache-2.0

Soundness rules for computed tables and interval certificates.
-/

namespace OrderTriple.Witness
open Packed

theorem Scan.free {m l h : ℕ} {js : List Job} (hm : 0 < m) (ha : Scan m js l h) :
    ClearRange m js l h := by
  induction ha with
  | part h => exact interval_sound hm h
  | join _ _ h₁ h₂ => exact h₁.join h₂

theorem from_scan {k : Pattern} {z : Zone} {w : Bundle} {M R T lim kt ku kv : ℕ}
    {bs : List (List ℕ)} {xs ys hs : List ℕ}
    (hp : patrol k z M R w lim = true)
    (hscan : Scan w.m (schedule k.sum w) 0 lim)
    (hb : sweepBank k.first 0 bs) (hu : shelves k.q 0 xs) (hv : shelves k.r 0 ys)
    (ht : T = markedList k.first z.e z.E z.L z.H bs hs)
    (h₁ : w.T = makeCrate (!k.sum) w.m kt w.dt T)
    (h₂ : w.U = makeCrate true w.m ku w.du (fetch false M xs))
    (h₃ : w.V = makeCrate k.sum w.m kv w.dv (fetch true M ys)) :
    Excluded k z := by
  refine excluded_run hb hu hv ht h₁ h₂ h₃ hp (Scan.free ?_ hscan)
  simp only [patrol,checkBundle,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact hp.2.1.1.1.1.1

theorem stored_bucket {r d p u k : ℕ} {xs : List ℕ}
    (h : rangeStock r (firstKey r) (lastKey r) xs)
    (hp : p = bucket xs r d u k) : hasBucket r d p := by
  rw [hp]
  exact bucket_sound h d u k

theorem stored_shelf {r i p u k : ℕ} {bs : List (List ℕ)}
    (hb : sweepBank r 0 bs) (hi : i < 4*caseBits r)
    (hp : p = flattenBand r i u k bs) : shelfOK r i p := by
  rw [hp]
  exact flattenBand_sound hb hi u k

end OrderTriple.Witness
