import Mathlib
namespace Q408
noncomputable section
def T (r : ℕ) (a : ℤ → ℚ) (n : ℤ) : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) ℚ := Matrix.of fun i j => a (n + i.val - j.val)
def D (a : ℤ → ℚ) (n : ℤ) := a (n+2) - a (n+1) - a n
def Initial (r : ℕ) (a : ℤ → ℚ) := (∀ n : ℤ, -(r : ℤ) ≤ n → n ≤ r → a n = 0) ∧ a (r+1) = 1 ∧ a (-(r : ℤ)-1) = (-1 : ℚ)^(r+2)
end
end Q408
open PowerSeries
noncomputable section
namespace Q408
def G (m : ℕ) : PowerSeries ℚ := (((1-X-X^2 : PowerSeries ℚ)⁻¹)*X)^m
def a (r : ℕ) (n : ℤ) : ℚ :=
  if 0 ≤ n then coeff n.toNat (G (r+1))
  else (-1 : ℚ)^(-n+1) * coeff (-n).toNat (G (r+1))

private theorem atNat (r n : ℕ) : a r n = coeff n (G (r+1)) := by simp [a]

private theorem small (r n : ℕ) (h : n ≤ r) : a r n = 0 := by
  rw [atNat, G, mul_pow, coeff_mul_X_pow']
  simp [show ¬r+1 ≤ n by omega]

private theorem atZero (r : ℕ) : a r 0 = 0 := by simpa using small r 0 (by omega)

theorem reflect (r : ℕ) (n : ℤ) : a r (-n) = (-1 : ℚ)^(n+1) * a r n := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp only [a, ite_eq_left (show 0 ≤ -n by omega), ite_eq_right (not_le.mpr h)]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), show n+1+(-n+1) = 2 by omega]
    norm_num
  · simp [h,atZero]
  · simp [a, h.le, not_le.mpr h]

theorem ini (r : ℕ) : Initial r (a r) := by
  have he : a r (r+1) = 1 := by
    rw [← Nat.cast_succ, atNat, G, mul_pow, coeff_mul_X_pow']
    simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv]
  refine ⟨?_, he, ?_⟩
  · intro n h k
    rcases le_total 0 n with hn|hn
    · simpa [Int.toNat_of_nonneg hn] using small r n.toNat (by omega)
    · have e : a r (-n) = 0 := by
        simpa [Int.toNat_of_nonneg (show 0 ≤ -n by omega)] using small r (-n).toNat (by omega)
      simpa [e] using reflect r (-n)
  · rw [show -(r:ℤ)-1 = -(r+1:ℤ) by omega, reflect, he, mul_one,
      show (r:ℤ)+1+1 = ((r+2:ℕ):ℤ) by omega, zpow_natCast]

private theorem relation (r : ℕ) :
    G (r+1) - G (r+1)*X - G (r+1)*X*X = G r * X := by
  have h := PowerSeries.inv_mul_cancel (1-X-X^2 : PowerSeries ℚ) (by simp)
  calc
    _ = G (r+1) * (1-X-X^2) := by ring
    _ = G r * X * ((1-X-X^2 : PowerSeries ℚ)⁻¹*(1-X-X^2)) := by
      unfold G
      rw [pow_succ]
      ring
    _ = _ := by rw [h, mul_one]

private def prev (r : ℕ) (n : ℤ) := if r = 0 then 0 else a (r-1) n

private theorem posStep (r : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    D (a r) n = prev r (n+1) := by
  lift n to ℕ using hn
  have h := congrArg (coeff (n+1+1)) (relation r)
  simp only [map_sub, coeff_succ_mul_X] at h
  unfold D prev
  rw [show (n:ℤ)+2 = ((n+1+1 : ℕ):ℤ) by omega, ← Nat.cast_succ, atNat, atNat, atNat,h]
  cases r with
  | zero => simp [G]
  | succ r => simp; rw [← Nat.cast_succ, atNat]

private theorem step (r : ℕ) (n : ℤ) : D (a r) n = prev r (n+1) := by
  by_cases hn : 0 ≤ n
  · exact posStep r n hn
  by_cases e : n = -1
  · subst n
    have h := reflect r 1
    norm_num at h
    norm_num [D,prev,h,atZero]
  let k := -n-2
  have h := posStep r k (by unfold k; omega)
  unfold D at *
  have ep : prev r (-(k+1)) = (-1:ℚ)^(k+1+1) * prev r (k+1) := by
    unfold prev
    split
    · simp
    · rw [reflect]
  rw [show n+2 = -k by unfold k; omega, show n+1 = -(k+1) by unfold k; omega,
      show n = -(k+2) by unfold k; omega, ep, reflect, reflect, reflect, ← h,
      show k+2+1 = k+1+1+1 by omega, zpow_add₀ (by norm_num) (k+1+1) 1,
      zpow_add₀ (by norm_num) (k+1) 1]
  norm_num
  ring

private theorem commute (m : ℕ) (f : ℤ → ℚ) :
    D^[m] (fun n => f (n+1)) = fun n => D^[m] f (n+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext n
    simp only [Function.iterate_succ_apply',D]
    rw [show n+2+1 = n+1+2 by omega]

theorem recu (r : ℕ) : D^[r+1] (a r) = 0 := by
  induction r with
  | zero => funext n; simpa [prev] using step 0 n
  | succ r ih =>
    have e : D (a (r+1)) = fun n => a r (n+1) := by
      funext n
      simpa [prev] using step (r+1) n
    rw [Function.iterate_succ_apply, e, commute, ih]
    rfl
end Q408

namespace Q408
open Matrix
private theorem offdiag {n : Type} [Fintype n] [DecidableEq n] (U L : Matrix n n ℚ) :
    (fromBlocks 0 U L 0).det = L.det * (-U).det := by
  let A : Matrix (n ⊕ n) (n ⊕ n) ℚ := fromBlocks (1 : Matrix n n ℚ) 1 0 1
  let B : Matrix (n ⊕ n) (n ⊕ n) ℚ := fromBlocks (1 : Matrix n n ℚ) 0 (-1) 1
  have ha : A.det = 1 := by simp [A,det_fromBlocks_zero₂₁]
  have hb : B.det = 1 := by simp [B,det_fromBlocks_zero₁₂]
  have e : B * (A * (fromBlocks 0 U L 0)) = fromBlocks L U 0 (-U) := by
    simp [A,B,fromBlocks_multiply]
  simpa [det_mul,ha,hb,det_fromBlocks_zero₂₁] using congrArg Matrix.det e

theorem det0 (r : ℕ) (a : ℤ → ℚ) (h : Initial r a) : (T r a 0).det = (-1 : ℚ)^(r+1) := by
  let L : Matrix (Fin (r+1)) (Fin (r+1)) ℚ := Matrix.of fun i j => a ((r:ℤ)+1+i.val-j.val)
  let U : Matrix (Fin (r+1)) (Fin (r+1)) ℚ := Matrix.of fun i j => a ((i.val:ℤ)-((r:ℤ)+1+j.val))
  let e := (finSumFinEquiv (m := r+1) (n := r+1)).trans (finCongr (show r+1+(r+1)=2*r+1+1 by omega))
  have he : (T r a 0).submatrix e e = fromBlocks 0 U L 0 := by
    ext i j
    cases i <;> cases j <;> simp [T, e, fromBlocks, L, U] <;>
      first | apply h.1 <;> omega | congr 1 <;> omega
  rw [← det_submatrix_equiv_self e, he, offdiag,det_neg]
  have hl : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    apply h.1 <;> omega
  have hu : U.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    apply h.1 <;> omega
  have l : ∀ i, L i i = 1 := by intro i; simp [L,h.2.1]
  have u : ∀ i, U i i = (-1 : ℚ)^(r+2) := by
    intro i
    change a _ = _
    convert h.2.2 using 2
    omega
  rw [det_of_isLowerTriangular L hl,det_of_isUpperTriangular hu]
  simp only [l,u,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_mul]
  have he : Even ((r+2)*(r+1)) := by rw [mul_comm]; exact Nat.even_mul_succ_self (r+1)
  rw [← pow_mul (-1 : ℚ) (r+2) (r+1), he.neg_one_pow, mul_one]
end Q408
namespace Q408
open Equiv Equiv.Perm Matrix
private theorem signA {n : ℕ} (f : Perm (Fin n)) :
    sign f = signAux f := by
  suffices ∀ s : Multiset (Fin n), ∀ h : ∀ x, x ∈ s, signAux3 f h = signAux f from
    this _ Finset.mem_univ
  intro s
  induction s using Quotient.inductionOn with
  | _ l =>
    intro h
    change signAux2 l f = signAux f
    exact (signAux_eq_signAux2 l f (Equiv.refl _) fun x _ => h x).symm

private theorem signR (r : ℕ) :
    sign (Fin.revPerm (n := 2*r+1)) = (-1 : ℤˣ)^r := by
  rw [signA, signAux]
  trans ∏ _x ∈ finPairsLT (2*r+1), (-1 : ℤˣ)
  · refine Finset.prod_congr rfl fun x hx => if_pos ?_
    have h := mem_finPairsLT.mp hx
    change x.1.rev ≤ x.2.rev
    rw [Fin.le_def, Fin.val_rev, Fin.val_rev]
    omega
  rw [Finset.prod_const]
  have hc : (finPairsLT (2*r+1)).card = r * (2*r+1) := by
    rw [finPairsLT, Finset.card_sigma]
    simp only [Finset.card_attachFin, Finset.card_range]
    rw [← Finset.sum_range fun i => i, Finset.sum_range_id]
    simp only [Nat.add_sub_cancel]
    rw [show (2*r+1)*(2*r) = r*(2*r+1)*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [hc, pow_mul, pow_add, pow_mul, pow_one, sq]
  simp

theorem minor (r : ℕ) (a : ℤ → ℚ) (n : ℤ) : (Matrix.of fun i j : Fin (2*r+1) => a (n+2*r-i.val-j.val)).det = (-1 : ℚ)^r * (T r a n).adjugate (Fin.last _) (Fin.last _) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have e := det_permute Fin.revPerm ((T r a n).submatrix Fin.castSucc Fin.castSucc)
  rw [signR] at e
  push_cast at e
  rw [← e]
  congr 1
  ext i j
  simp only [T, Matrix.of_apply, submatrix_apply, id_eq, Fin.val_castSucc]
  change a _ = a (n + (i.rev.val : ℤ) - j.val)
  rw [Fin.val_rev]
  congr 1
  omega
end Q408

namespace Q408

-- Evaluate the sandwich at (r,r) to avoid expanding either inverse.
theorem corner (r : ℕ) (a : ℤ → ℚ) (h : Initial r a) (hu : IsUnit (T r a 0).det) (n : ℤ) :
    ((T r a 0)⁻¹ * T r a (-n) * (T r a 0)⁻¹) (Fin.last _) (Fin.last _) =
      (-1 : ℚ)^(r+2) * a (-n) := by
  let i : Fin (2*r+1+1) := ⟨r, by omega⟩
  let l := Fin.last (2*r+1)
  let B := (T r a 0)⁻¹ * T r a (-n) * (T r a 0)⁻¹
  have sand : T r a 0 * B * T r a 0 = T r a (-n) := by
    dsimp only [B]
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul,
      mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have entry : (T r a 0 * B * T r a 0) i i = (-1 : ℚ)^(r+2) * B l l := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · have hl : T r a 0 l i = 1 := by
        change a (0 + ((2*r+1 : ℕ) : ℤ) - (r : ℤ)) = 1
        convert h.2.1 using 2 <;> omega
      rw [hl, mul_one, Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · have hi : T r a 0 i l = (-1 : ℚ)^(r+2) := by
          change a (0 + (r : ℤ) - ((2*r+1 : ℕ) : ℤ)) = _
          convert h.2.2 using 2 <;> omega
        rw [hi]
      · intro j _ hj
        have hj' : j.val ≠ 2*r+1 := fun e => hj (Fin.ext e)
        have hz : T r a 0 i j = 0 := by
          change a (0 + (r : ℤ) - (j.val : ℤ)) = 0
          apply h.1 <;> omega
        rw [hz, zero_mul]
    · intro j _ hj
      have hj' : j.val ≠ 2*r+1 := fun e => hj (Fin.ext e)
      have hz : T r a 0 j i = 0 := by
        change a (0 + (j.val : ℤ) - (r : ℤ)) = 0
        apply h.1 <;> omega
      rw [hz, mul_zero]
  rw [sand] at entry
  change a (-n + (r : ℤ) - r) = _ at entry
  rw [add_sub_cancel_right] at entry
  change B l l = _
  rw [entry, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Q408
namespace Q408
open Matrix
theorem translate {M : Type} [Monoid M] (f : ℤ → M) (s t : M)
    (hs : ∀ n : ℤ, s * f n = f (n+1)) (hc : ∀ x y : M, s*x = s*y → x=y)
    (ht : f 0 * t = 1) (n k : ℤ) : f n * t * f k = f (n+k) := by
  induction n using Int.induction_on with
  | zero => rw [ht, one_mul, zero_add]
  | succ i ih =>
    rw [← hs, mul_assoc s, mul_assoc s, ih, hs]
    congr 1
    omega
  | pred i ih =>
    apply hc
    rw [← mul_assoc, ← mul_assoc, hs, hs, sub_add_cancel, ih]
    congr 1
    omega

theorem detShift (f : ℤ → ℚ) (s : ℚ) (hs : ∀ n : ℤ, s * f n = f (n+1))
    (hu : s ≠ 0) (h0 : f 0 = s) (n : ℤ) : f n = s^(n+1) := by
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => rw [← hs, ih, zpow_add₀ hu (↑i + 1) 1, zpow_one, mul_comm]
  | pred i ih =>
    apply mul_left_cancel₀ hu
    rw [hs, sub_add_cancel, ih, zpow_add₀ hu _ 1, zpow_one, mul_comm]
end Q408

namespace Q408
open Matrix

private theorem coeffs (r : ℕ) :
    ∃ c : Fin (2*r+1+1) → ℚ, c 0 = -(-1 : ℚ)^(r+1) ∧
    ∀ (a : ℤ → ℚ) (n : ℤ), D^[r+1] a n =
      a (n + ↑(2*r+1+1 : ℕ)) - ∑ i, c i * a (n + i.val) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, by norm_num, ?_⟩
    intro a n
    simp [D, Fin.sum_univ_two]
    ring
  | succ r ih =>
    obtain ⟨c,hc,h⟩ := ih
    let k := 2*r+1+1
    let δ : ℕ → Fin (2*(r+1)+1+1) → ℚ := fun j i => if i.val = j then 1 else 0
    have eval (a : ℤ → ℚ) (n : ℤ) (j : ℕ) (hj : j < 2*(r+1)+1+1) :
        ∑ i, δ j i * a (n+i.val) = a (n+j) := by
      rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin (2*(r+1)+1+1))]
      · simp [δ]
      · intro b _ hb
        simp [δ, show b.val ≠ j from fun e => hb (Fin.ext e)]
      · simp
    refine ⟨fun i => δ (k+1) i + δ k i +
      ∑ j, c j * (δ (j.val+2) i - δ (j.val+1) i - δ j.val i), ?_, ?_⟩
    · have hk : k ≠ 0 := by unfold k; omega
      simp [δ, hk.symm, eq_comm (a := (0:ℕ)), Fin.val_eq_zero_iff, hc, pow_succ]
    · intro a n
      rw [Function.iterate_succ_apply, h]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc,
        sub_mul]
      rw [eval a n _ (by unfold k; omega), eval a n _ (by unfold k; omega), Finset.sum_comm]
      have e (j : Fin (2*r+1+1)) :
          (∑ i, c j * (δ (j.val+2) i * a (n+i.val) - δ (j.val+1) i * a (n+i.val) -
             δ j.val i * a (n+i.val))) = c j * D a (n+j.val) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          eval a n _ (by omega), eval a n _ (by omega), eval a n _ (by omega)]
        simp [D, add_assoc]
      simp_rw [e]
      unfold D
      dsimp [k]

      ring

private def shiftStep {k : ℕ} (c : Fin (k+1) → ℚ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.of (Fin.lastCases c (fun i j => if i.succ = j then 1 else 0))

private theorem shiftStep_det {k : ℕ} (c : Fin (k+1) → ℚ) :
    (shiftStep c).det = (-1 : ℚ)^k * c 0 := by
  have E : (shiftStep c).submatrix (Fin.last k).succAbove Fin.succ = 1 := by
    ext i j
    simp [shiftStep, Matrix.one_apply]
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last k)]
  · rw [E]
    simp [shiftStep]
  · intro i _ hi
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simp [shiftStep]
  · simp

theorem shift (r : ℕ) (a : ℤ → ℚ) (h : D^[r+1] a = 0) :
    ∃ S : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) ℚ,
    S.det = (-1 : ℚ)^(r+1) ∧ ∀ n : ℤ, S * T r a n = T r a (n+1) := by
  obtain ⟨c,hc,e⟩ := coeffs r
  refine ⟨shiftStep c, ?_, ?_⟩
  · rw [shiftStep_det, hc, pow_succ (-1 : ℚ) (2*r), pow_mul]
    norm_num
  · intro n
    ext i j
    induction i using Fin.lastCases with
    | last =>
      have q := e a (n - j.val)
      rw [h, Pi.zero_apply, eq_comm, sub_eq_zero] at q
      simp only [Matrix.mul_apply, shiftStep, Matrix.of_apply, Fin.lastCases_last, T,
        Fin.val_last]
      convert q.symm using 1
      · apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega
      · congr 1
        omega
    | cast i =>
      simp [Matrix.mul_apply, shiftStep, T]
      congr 1
      omega
end Q408


namespace Q408

theorem hoggatt_bicknell_johnson (r : ℕ) (n : ℤ) :
    (Matrix.of fun i j : Fin (2*r+1) => a r (n+2*r-i.val-j.val)).det =
      (-1 : ℚ)^((r : ℤ)*(n+1)) * a r n := by
  obtain ⟨S,hS,ht⟩ := shift r (a r) (recu r)
  have hd := det0 r (a r) (ini r)
  have hu : IsUnit (T r (a r) 0).det := by rw [hd]; simp
  have hs : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (by rw [hS]; simp)
  have hf : (T r (a r) n).det = ((-1 : ℚ)^(r+1))^(n+1) := by
    apply detShift (fun i => (T r (a r) i).det) _ _ (by simp) hd
    intro i
    rw [← hS, ← Matrix.det_mul, ht]
  let U := (T r (a r) 0)⁻¹
  have hright : T r (a r) n * (U * T r (a r) (-n) * U) = 1 := by
    rw [← mul_assoc, ← mul_assoc, translate (T r (a r)) S U ht
      (fun _ _ h => hs.mul_right_inj.mp h) (Matrix.mul_nonsing_inv _ hu), add_neg_cancel]
    exact Matrix.mul_nonsing_inv _ hu
  have hadj : (T r (a r) n).adjugate =
      (T r (a r) n).det • (U * T r (a r) (-n) * U) := by
    calc
      _ = (T r (a r) n).adjugate * (T r (a r) n * (U * T r (a r) (-n) * U)) := by rw [hright, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [minor, hadj, Matrix.smul_apply, smul_eq_mul, hf]
  unfold U
  rw [corner r _ (ini r) hu, reflect]
  have he : (-1 : ℚ)^(2*(n+(r : ℤ)+2)) = 1 := by rw [zpow_mul]; norm_num
  rw [← zpow_natCast, ← zpow_natCast (-1 : ℚ) (r+1), ← zpow_natCast (-1 : ℚ) (r+2),
      ← zpow_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  push_cast
  rw [show (r : ℤ) + (r+1)*(n+1) + (r+2) + (n+1) = r*(n+1) + 2*(n+r+2) by ring,
    zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), he, mul_one]
end Q408

theorem Conjectures.CenterManuscripts.FibonacciHankelIdentity : (by
  classical
  exact ∀ r : ℕ, let F := (((1-PowerSeries.X-PowerSeries.X^2 : PowerSeries ℚ)⁻¹)*PowerSeries.X)^(r+1); let a := fun n : ℤ => if 0 ≤ n then PowerSeries.coeff n.toNat F else (-1 : ℚ)^(-n+1) * PowerSeries.coeff (-n).toNat F; ∀ n : ℤ, (Matrix.of fun i j : Fin (2*r+1) => a (n+2*r-i.val-j.val)).det = (-1 : ℚ)^((r : ℤ)*(n+1)) * a n) := by
  intro r
  exact Q408.hoggatt_bicknell_johnson r
