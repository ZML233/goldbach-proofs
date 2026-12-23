import Mathlib

open scoped BigOperators

/-!
A 47-term factorization from Fawzi et al., Discovering faster matrix
multiplication algorithms with reinforcement learning, Nature 610 (2022),
doi:10.1038/s41586-022-05172-4.
Data copyright 2022 DeepMind Technologies Limited, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Source: https://github.com/google-deepmind/alphatensor/blob/main/algorithms/factorizations_f2.npz
SHA256: 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da
The coefficient data in the next three definitions is adapted by packing each
47-entry row into a binary natural number and transposing the output indices.
The data retains its CC BY 4.0 license. The proof below independently checks
every coefficient identity.
-/

namespace MatmulRankFourBinary

private def uMask : Fin 4 → Fin 4 → ℕ :=
  ![![71920, 274877915008, 6287, 119344221569024],
    ![42335635245060, 180945420418, 103087605902, 13770405445632],
    ![74771085725920, 30924033425536, 106208132337728, 603729035264],
    ![79177722259712, 146297331456, 1169065775616, 105570845769728]]

private def vMask : Fin 4 → Fin 4 → ℕ :=
  ![![3388, 105557444845664, 2203318234380, 32989845192736],
    ![274877973674, 18829422626304, 8942192174336, 17729626112170],
    ![5737, 1168264664672, 38551639064588, 105278603274],
    ![65424959922176, 26405459910656, 1117319626752, 37952713916416]]

private def wMask : Fin 4 → Fin 4 → ℕ :=
  ![![275951648785, 70370086769217, 10215229716, 5260395479170],
    ![2200301469711, 36956646440960, 2200849874944, 587541250048],
    ![17595441676400, 70371999891456, 121517711220736, 22543344599040],
    ![1375467529984, 1100858441728, 10206896128, 26552381079552]]

private def coeff (m : Fin 4 → Fin 4 → ℕ) (q : Fin 47)
    (i j : Fin 4) : ℕ :=
  if (m i j).testBit q.val then 1 else 0

private theorem finite_coeffs :
    ∀ (i i' j j' k k' : Fin 4),
    (∑ q : Fin 47, coeff uMask q i j * coeff vMask q j' k * coeff wMask q i' k') % 2 =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  intro i i' j
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide +kernel

private theorem cast_coeffs (i i' j j' k k' : Fin 4) :
    ∑ q : Fin 47, (coeff uMask q i j : ZMod 2) *
      (coeff vMask q j' k : ZMod 2) * (coeff wMask q i' k' : ZMod 2) =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  have h := congrArg (fun a : ℕ => (a : ZMod 2)) (finite_coeffs i i' j j' k k')
  rw [ZMod.natCast_mod, Nat.cast_sum] at h
  simp only [Nat.cast_mul] at h
  split_ifs at h ⊢ <;> simpa using h

end MatmulRankFourBinary

theorem Conjectures.MatmulRank.FourBinary47 : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    MM (ZMod 2) 4 4 4 47) := by
  exact ⟨fun q i j => MatmulRankFourBinary.coeff MatmulRankFourBinary.uMask q i j,
    fun q j k => MatmulRankFourBinary.coeff MatmulRankFourBinary.vMask q j k,
    fun q i k => MatmulRankFourBinary.coeff MatmulRankFourBinary.wMask q i k,
    MatmulRankFourBinary.cast_coeffs⟩
