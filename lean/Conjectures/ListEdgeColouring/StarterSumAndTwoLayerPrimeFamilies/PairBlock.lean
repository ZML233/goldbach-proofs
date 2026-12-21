import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.CrossingSign

open scoped BigOperators
open Finset

namespace PfaffianBridgeResearch

abbrev IncPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

def blockPt {m : ℕ} (i : Fin m) (a : Fin 2) : Fin (m * 2) :=
  finProdFinEquiv (i, a)

theorem blockPt_lt {m : ℕ} (i j : Fin m) (a b : Fin 2) :
    blockPt i a < blockPt j b ↔ i < j ∨ i = j ∧ a < b := by
  change a.val + 2 * i.val < b.val + 2 * j.val ↔ _
  omega

abbrev BlockPairs (m : ℕ) := Fin m ⊕ (IncPair m × Fin 2 × Fin 2)

def blockPairJoin {m : ℕ} : BlockPairs m → IncPair (m * 2)
  | .inl i => ⟨(blockPt i 0, blockPt i 1), (blockPt_lt _ _ _ _).mpr (.inr ⟨rfl, by decide⟩)⟩
  | .inr (p, a, b) =>
    ⟨(blockPt p.val.1 a, blockPt p.val.2 b), (blockPt_lt _ _ _ _).mpr (.inl p.prop)⟩

def blockPairSplit {m : ℕ} (p : IncPair (m * 2)) : BlockPairs m :=
  let a : Fin m × Fin 2 := finProdFinEquiv.symm p.val.1
  let b : Fin m × Fin 2 := finProdFinEquiv.symm p.val.2
  if h : a.1 < b.1 then .inr (⟨(a.1, b.1), h⟩, a.2, b.2) else .inl a.1

def blockPairsEquiv (m : ℕ) : BlockPairs m ≃ IncPair (m * 2) where
  toFun := blockPairJoin
  invFun := blockPairSplit
  left_inv x := by
    rcases x with i | ⟨p,a,b⟩
    · simp [blockPairSplit, blockPairJoin, blockPt]
    · simp [blockPairSplit, blockPairJoin, blockPt, p.prop]
  right_inv p := by
    let a : Fin m × Fin 2 := finProdFinEquiv.symm p.val.1
    let b : Fin m × Fin 2 := finProdFinEquiv.symm p.val.2
    have ha : blockPt a.1 a.2 = p.val.1 := by simpa [blockPt, a] using
      (finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m*2)).apply_symm_apply p.val.1
    have hb : blockPt b.1 b.2 = p.val.2 := by simpa [blockPt, b] using
      (finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m*2)).apply_symm_apply p.val.2
    have hl : blockPt a.1 a.2 < blockPt b.1 b.2 := by rw [ha, hb]; exact p.prop
    have hcases := (blockPt_lt _ _ _ _).mp hl
    change blockPairJoin (if h : a.1 < b.1 then .inr (⟨(a.1,b.1),h⟩,a.2,b.2)
      else .inl a.1) = p
    by_cases h : a.1 < b.1
    · simp only [dite_eq_left h, blockPairJoin]
      exact Subtype.ext (Prod.ext ha hb)
    · have hh := hcases.resolve_left h
      have h0 : a.2 = 0 := by omega
      have h1 : b.2 = 1 := by omega
      simp only [dite_eq_right h, blockPairJoin]
      apply Subtype.ext
      apply Prod.ext
      · simpa only [h0] using ha
      · simpa only [← hh.1, h1] using hb

def sigmaPairsEquiv (n : ℕ) : pairsLT n ≃ IncPair n where
  toFun p := ⟨(p.val.2, p.val.1), Finset.mem_Iio.mp (Finset.mem_sigma.mp p.prop).2⟩
  invFun p := ⟨⟨p.val.2,p.val.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr p.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sign_inc_pairs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (π.sign : ℤ) = ∏ p : IncPair n, dir (π p.val.1) (π p.val.2) := by
  rw [perm_sign_prod_flip]
  calc
    _ = ∏ p ∈ pairsLT n, dir (π p.2) (π p.1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h := Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2
      simp [flip, dir, h]
    _ = ∏ p : (pairsLT n), dir (π p.val.2) (π p.val.1) :=
      (Finset.prod_coe_sort (pairsLT n) (fun p => dir (π p.2) (π p.1))).symm
    _ = _ := Fintype.prod_equiv (sigmaPairsEquiv n) _ _ fun p => rfl

def blockCross {m n : ℕ} (q : Fin (m * 2) → Fin n) (p : IncPair m) : ℤ :=
  crossSign (q (blockPt p.val.1 0)) (q (blockPt p.val.1 1))
    (q (blockPt p.val.2 0)) (q (blockPt p.val.2 1))

theorem signs_split {m n : ℕ} (q : Fin (m * 2) → Fin n) :
    (∏ p : IncPair (m * 2), dir (q p.val.1) (q p.val.2)) =
      (∏ i : Fin m, dir (q (blockPt i 0)) (q (blockPt i 1))) * ∏ p, blockCross q p := by
  let f (p : IncPair (m * 2)) := dir (q p.val.1) (q p.val.2)
  have hr : (∏ p : IncPair (m * 2), f p) =
      ∏ a : BlockPairs m, f (blockPairJoin a) :=
    Fintype.prod_equiv (blockPairsEquiv m).symm _ _ fun x => by
      change f x = f ((blockPairsEquiv m) ((blockPairsEquiv m).symm x))
      rw [Equiv.apply_symm_apply]
  rw [hr, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [Fintype.prod_prod_type, blockCross, crossSign, f, blockPairJoin, Fin.prod_univ_two, mul_assoc]

def withinBlock {m n : ℕ} (q : Fin (m * 2) → Fin n) : ℤ :=
  ∏ i : Fin m, dir (q (blockPt i 0)) (q (blockPt i 1))

def pairSign {m n : ℕ} (q : Fin (m * 2) → Fin n) : ℤ := ∏ p : IncPair m, blockCross q p

theorem withinBlock_sq {m n : ℕ} (q : Fin (m * 2) → Fin n) :
    withinBlock q * withinBlock q = 1 := by
  unfold withinBlock
  rw [← Finset.prod_mul_distrib]
  simp only [dir_sq, Finset.prod_const_one]

theorem sign_blocks {m : ℕ} (q : Equiv.Perm (Fin (m * 2))) :
    (q.sign : ℤ) = withinBlock q * pairSign q := by rw [sign_inc_pairs, signs_split, withinBlock, pairSign]

theorem sign_blocks_oriented {m : ℕ} (q : Equiv.Perm (Fin (m * 2)))
    (hq : ∀ i, q (blockPt i 0) < q (blockPt i 1)) : (q.sign : ℤ) = pairSign q := by
  rw [sign_blocks]
  simp [withinBlock, dir, hq]

theorem sign_blocks_relabel {m : ℕ} (q π : Equiv.Perm (Fin (m * 2)))
    (hq : ∀ i, q (blockPt i 0) < q (blockPt i 1)) :
    pairSign (π * q : Equiv.Perm _) = (π.sign : ℤ) * withinBlock (π * q : Equiv.Perm _) * pairSign q := by
  have h := sign_blocks (π * q)
  rw [map_mul, Units.val_mul, sign_blocks_oriented q hq] at h
  calc
    _ = withinBlock (π*q : Equiv.Perm _) *
        (withinBlock (π*q : Equiv.Perm _) * pairSign (π*q : Equiv.Perm _)) := by
          rw [← mul_assoc, withinBlock_sq, one_mul]
    _ = _ := by rw [← h]; ring


end PfaffianBridgeResearch
