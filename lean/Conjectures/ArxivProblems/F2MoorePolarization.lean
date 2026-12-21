import Mathlib

namespace F2Moore
open Finset

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

noncomputable def q (c u : K) : K := u ^ 2 + c * u

noncomputable def D (x : Fin n → K) : K :=
  (Matrix.of fun i j : Fin n => x i ^ (2 ^ j.val : ℕ)).det

lemma D_succ (x : Fin (n+1) → K) :
    D x = x 0 * D (fun i : Fin n => q (x 0) (x i.succ)) := by
  let B := Matrix.of fun i : Fin (n+1) =>
    Fin.cases (motive := fun _ => K) (x i)
      (fun j : Fin n => q (x 0) (x i) ^ (2 ^ j.val : ℕ))
  trans B.det
  · refine Matrix.det_eq_of_forall_col_eq_smul_add_pred
      (fun j : Fin n => x 0 ^ (2 ^ j.val : ℕ)) ?_ ?_
    · intro i
      simp [B]
    · intro i j
      simp only [B, Matrix.of_apply, Fin.cases_succ, Fin.val_succ, Fin.val_castSucc, q]
      rw [add_pow_char_pow _ _ 2, mul_pow, CharTwo.add_cancel_right,
          ← pow_mul, pow_succ']
  · rw [Matrix.det_succ_row_zero, sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, B, Matrix.of_apply, Fin.cases_zero,
        Fin.succAbove_zero]
      congr 1
    · intro j _ hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        have h : q (x 0) (x 0) = 0 := by simp [q, sq, CharTwo.add_self_eq_zero]
        simp [B, h]
    · simp

noncomputable def diff (c : K) (f : K → K) (b : K) : K := f (b + c) - f b

noncomputable def M (x : Fin n → K) (f : K → K) : K → K :=
  (List.finRange n).foldr (fun i => diff (x i)) f

omit [CharP K 2] in
lemma M_succ (x : Fin (n+1) → K) (f : K → K) :
    M x f = diff (x 0) (M (fun i : Fin n => x i.succ) f) := by
  simp [M, List.finRange_succ, List.foldr_map]

omit [CharP K 2] in
lemma M_diff (x : Fin n → K) (c : K) (f : K → K) :
    diff c (M x f) = M x (diff c f) := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ, M_succ, ← ih]
    funext b
    simp only [diff, add_right_comm b c (x 0)]
    abel

omit [CharP K 2] in
lemma M_lin (x : Fin n → K) (c : K) (f g : K → K) (a : K) :
    M x (fun u => c * f u + g u) a = c * M x f a + M x g a := by
  induction n generalizing a with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ, M_succ, M_succ]
    simp only [diff, ih]
    ring

lemma M_q (x : Fin n → K) (c : K) (f : K → K) (a : K) :
    M x (fun u => f (q c u)) a = M (fun i => q c (x i)) f (q c a) := by
  induction n generalizing a with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ, M_succ]
    have h (b : K) : q c (a + b) = q c a + q c b := by
      unfold q
      rw [CharTwo.add_sq]
      ring
    simp only [diff, ih, h]

omit [CharP K 2] in
lemma M_zero (x : Fin n → K) (a : K) : M x (fun _ => 0) a = 0 := by
  induction n generalizing a with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ]
    simp [diff, ih]

-- Both u and u+c satisfy z² = c*z + q c u.
noncomputable def W (c : K) (m r : ℕ) (u : K) :=
  q c u ^ r * diff c (fun v => v ^ m) u

lemma W_rec (c : K) (m r : ℕ) :
    W c (m+2) r = fun u => c * W c (m+1) r u + W c m (r+1) u := by
  funext u
  have hv (z : K) (hz : q c z = q c u) :
      z ^ (m+2) = c * z ^ (m+1) + q c u * z ^ m := by
    have hz' : z ^ 2 = c * z + q c u := by
      rw [← hz, q, add_comm, CharTwo.add_cancel_right]
    rw [pow_add, hz', pow_succ]
    ring
  have h : q c (u+c) = q c u := by
    unfold q
    rw [CharTwo.add_sq, mul_add, ← sq c, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  simp only [W, diff, hv (u+c) h, hv u rfl, pow_succ _ r]
  ring

lemma M_pow (x : Fin n → K) (a : K) (m : ℕ) (hm : m+1 ≤ 2^n) :
    M x (fun u => u ^ m) a = if m+1 = 2^n then D x else 0 := by
  induction n generalizing a m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, M, D]
  | succ n ih =>
    let c := x 0
    let y := fun i : Fin n => x i.succ
    let z := fun i : Fin n => q c (y i)
    have aux (d r : ℕ) (hd : 2*r+d+1 ≤ 2^n*2) :
        M y (W c d r) a = if 2*r+d+1 = 2^n*2 then c * D z else 0 := by
      induction d using Nat.strong_induction_on generalizing r with
      | ind d recu =>
        match d with
        | 0 =>
          have h0 : W c 0 r = fun _ => 0 := by funext u; simp [W, diff]
          rw [h0, M_zero, ite_eq_right (by omega)]
        | 1 =>
          have h1 : W c 1 r = fun u => c * (q c u)^r + 0 := by
            funext u
            simp [W, diff, mul_comm]
          rw [h1, M_lin, M_zero, add_zero, M_q y c (fun u => u^r), ih _ _ _ (by omega)]
          by_cases hr : r+1 = 2^n
          · rw [ite_eq_left hr, ite_eq_left (by omega)]
          · rw [ite_eq_right hr, mul_zero, ite_eq_right (by omega)]
        | d+2 =>
          rw [W_rec, M_lin, recu (d+1) (by omega) r (by omega),
            recu d (by omega) (r+1) (by omega), ite_eq_right (by omega), mul_zero, zero_add]
          rw [show 2*(r+1)+d+1 = 2*r+(d+2)+1 by omega]
    rw [M_succ, M_diff, D_succ, pow_succ]
    rw [pow_succ] at hm
    have hw : W c m 0 = diff c (fun u => u ^ m) := by funext u; simp [W]
    simpa only [hw, mul_zero, zero_add, y, z, c] using aux m 0 (by omega)

noncomputable def P {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → K) : K :=
  ∏ I ∈ s.powerset.erase ∅, ∑ i ∈ I, x i

omit [CharP K 2] in
lemma P_map {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (s : Finset ι) (x : κ → K) : P (s.map e) x = P s (fun i => x (e i)) := by
  symm
  refine prod_bij (fun I _ => I.map e) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hne, hs⟩ := mem_erase.mp hI
    exact mem_erase.mpr ⟨by simpa using hne, mem_powerset.mpr
      (subset_map_iff.mpr ⟨I, mem_powerset.mp hs, rfl⟩)⟩
  · exact fun _ _ _ _ h => map_injective e h
  · intro J hJ
    obtain ⟨hne, hs⟩ := mem_erase.mp hJ
    obtain ⟨I, hi, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs)
    exact ⟨I, mem_erase.mpr ⟨by simpa using hne, mem_powerset.mpr hi⟩, rfl⟩
  · intro I _
    exact (sum_map I e x).symm

lemma P_insert {ι : Type} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s) (x : ι → K) :
    P (insert a s) x = x a * P s (fun i => q (x a) (x i)) := by
  have no {I : Finset ι} (hI : I ∈ s.powerset) : a ∉ I :=
    fun h => ha (mem_powerset.mp hI h)
  have inj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) :=
    insert_erase_invOn.2.injOn.mono (fun _ h => no h)
  have dis : Disjoint (s.powerset.erase ∅) (s.powerset.image (insert a)) := by
    refine disjoint_left.mpr fun I hi hj => ?_
    obtain ⟨J, _, rfl⟩ := mem_image.mp hj
    exact no (mem_erase.mp hi).2 (mem_insert_self a J)
  have hem : ∅ ∉ s.powerset.image (insert a) := by simp
  unfold P
  rw [powerset_insert, erase_union_distrib, erase_eq_of_notMem hem, prod_union dis, prod_image inj]
  rw [← mul_prod_erase s.powerset (fun I => ∑ i ∈ insert a I, x i) (show ∅ ∈ s.powerset by simp)]
  rw [sum_insert (notMem_empty a), sum_empty, add_zero, mul_left_comm, ← prod_mul_distrib]
  refine congrArg (x a * ·) (prod_congr rfl fun I hI => ?_)
  rw [sum_insert (no (mem_erase.mp hI).2)]
  simp only [q, sum_add_distrib, ← CharTwo.sum_sq, ← mul_sum]
  ring

lemma D_eq_P (x : Fin n → K) : D x = P univ x := by
  induction n with
  | zero =>
    have hu : (univ : Finset (Fin 0)) = ∅ := by simp
    rw [P, hu]
    simp [D]
  | succ n ih =>
    let s := univ.map (Fin.succEmb n)
    have hs : (0 : Fin (n+1)) ∉ s := by simp [s]
    have hu : (univ : Finset (Fin (n+1))) = insert 0 s := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [s]
    rw [D_succ, ih, hu, P_insert hs, P_map]
    rfl

end F2Moore

theorem Conjectures.ArxivProblems.F2MoorePolarization :
∀ (K : Type) [Field K] [CharP K 2] (t : ℕ), 1 ≤ t →
∀ (x : Fin t → K) (a : K),
let diff := fun (i : Fin t) (f : K → K) (b : K) => f (b + x i) - f b
let mixed := (List.finRange t).foldr diff (fun b : K => b ^ (2 ^ t - 1 : ℕ))
let D := (Matrix.of fun i j : Fin t => x i ^ (2 ^ j.val : ℕ)).det
let subsets := (Finset.univ : Finset (Fin t)).powerset.erase ∅
mixed a = D ∧ D = ∏ I ∈ subsets, ∑ i ∈ I, x i := by
  intro K _ _ t _ x a
  constructor
  · have e : 2^t - 1 + 1 = (2 : ℕ)^t := Nat.sub_add_cancel (Nat.two_pow_pos _)
    exact (F2Moore.M_pow x a _ e.le).trans (ite_eq_left e)
  · exact F2Moore.D_eq_P x
