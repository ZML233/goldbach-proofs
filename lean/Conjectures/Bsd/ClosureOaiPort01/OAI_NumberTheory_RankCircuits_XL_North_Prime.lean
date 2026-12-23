import Mathlib.Data.Nat.Prime.Defs

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/XL/North/Prime.lean
   Original module: OAI.NumberTheory.RankCircuits.XL.North.Prime -/
/-! XL indexed by primes of ℕ. -/
section
namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
