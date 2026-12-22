import Mathlib

namespace CutCapacity
open Finset

variable {k n m r : ℕ}

-- The return-state idea also appears for a single boundary in the public
-- proof TmReturnWordCapacity. We use suffix words at variable boundaries,
-- count all disjoint completions and add the entropy inequalities.
lemma count (w : Fin n → List (Fin k))
    (hl : ∀ i, (w i).length ≤ r)
    (hs : ∀ i j, w i <+: w j → i = j) :
    (∑ i, k ^ (r - (w i).length)) ≤ k ^ r := by
  let F := fun i => Fin (r - (w i).length) → Fin k
  let v : (Σ i, F i) → List.Vector (Fin k) r :=
    fun ⟨i,u⟩ => ⟨w i ++ List.ofFn u, by simp [Nat.add_sub_of_le (hl i)]⟩
  have hin : Function.Injective v := by
    rintro ⟨i,u⟩ ⟨j,t⟩ he
    have h : w i ++ List.ofFn u = w j ++ List.ofFn t := congrArg List.Vector.toList he
    have hi : w i <+: w j ++ List.ofFn t := ⟨_,h⟩
    have hj : w j <+: w j ++ List.ofFn t := ⟨_,rfl⟩
    have e : i = j := (List.prefix_or_prefix_of_prefix hi hj).elim (hs _ _)
      (fun g => (hs _ _ g).symm)
    subst j
    exact congrArg (Sigma.mk i) (List.ofFn_injective (List.append_cancel_left h))
  let g := (Equiv.vectorEquivFin (Fin k) r) ∘ v
  simpa [F,Fintype.card_sigma,Fintype.card_fun] using
    Fintype.card_le_of_injective g ((Equiv.vectorEquivFin (Fin k) r).injective.comp hin)

lemma entropy (L : Fin n → ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    (hl : ∀ i, L i ≤ r) (hw : (∑ i, k ^ (r - L i)) ≤ k ^ r) :
    (n : ℝ) * Real.log n ≤ (∑ i, (L i : ℝ)) * Real.log k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn' : 0 < (n : ℝ) := by positivity
  have hw' : (∑ i, (k : ℝ) ^ (r - L i)) ≤ (k : ℝ) ^ r := by exact_mod_cast hw
  have h (i : Fin n) :
      Real.log n - L i * Real.log k ≤ (n : ℝ) * (k : ℝ)^(r-L i) / k^r - 1 := by
    have t := Real.log_le_sub_one_of_pos
      (x := (n : ℝ) * (k : ℝ)^(r-L i) / k^r) (by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Nat.cast_sub (hl i)] at t
    linarith
  have h' := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,sum_sub_distrib, ← sum_div,← mul_sum, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at h'
  have hh := (div_le_iff₀ (show (0 : ℝ) < k^r by positivity)).mpr
    (mul_le_mul_of_nonneg_left hw' hn'.le)
  linarith

lemma joint (L : Fin n → Fin m → ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hr : ∀ i, (∑ j, L i j) ≤ r)
    (free : ∀ j, ∃ w : Fin n → List (Fin k), (∀ i, (w i).length = L i j) ∧
      ∀ i l, w i <+: w l → i = l) : n^m ≤ k^r := by
  by_cases hn : n = 0
  · simp [hn,hm.ne']
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn' : (0 : ℝ) < n := by positivity
  have h (j : Fin m) :
      (n : ℝ) * Real.log n ≤ (∑ i, (L i j : ℝ)) * Real.log k := by
    obtain ⟨w,hw,hf⟩ := free j
    have hle (i : Fin n) : L i j ≤ r :=
      (single_le_sum (f:=L i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hr i)
    apply entropy (fun i => L i j) hk (Nat.pos_of_ne_zero hn) hle
    simpa only [hw] using count (r:=r) w (fun i => (hw i).le.trans (hle i)) hf
  have hh := sum_le_sum (s:=univ) fun j _ => h j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,sum_comm] at hh
  have hi : ∑ i, ∑ j, (L i j : ℝ) ≤ n*(r : ℝ) := by
    have ht := sum_le_sum (s:=univ) fun i _ => hr i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
    exact_mod_cast ht
  suffices (n : ℝ)^m ≤ (k : ℝ)^r by exact_mod_cast this
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith only [hh,mul_le_mul_of_nonneg_right hi (Real.log_nonneg hk')]

end CutCapacity

theorem Conjectures.Goldbach.TmJointCutReturnBudget : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      ∀ (n m r : ℕ) (a : Fin n → ℕ → State) (T : Fin n → ℕ) (c : Fin m → ℤ),
        let count := fun (i : Fin n) (j : Fin m) =>
          ((List.range (T i)).filter (fun t =>
            decide ((a i t).2.1 = c j + 1 ∧ (a i (t + 1)).2.1 = c j))).length
        2 ≤ k → 0 < m → Function.Injective c →
        (∀ i, valid (a i) (T i)) →
        (∀ i j, (a i 0).1 = (a j 0).1) →
        (∀ i, (a i 0).2.1 = 0 ∧ (a i (T i)).2.1 ≤ 0) →
        (∀ j, 0 ≤ c j) →
        (∀ i l j, ∀ x : ℤ, x ≤ c j → (a i 0).2.2 x = (a l 0).2.2 x) →
        (∀ i l, i ≠ l → ∀ j, ∃ x : ℤ, x ≤ c j ∧
          (a i (T i)).2.2 x ≠ (a l (T l)).2.2 x) →
        (∀ i, (List.ofFn (fun j : Fin m => count i j)).sum ≤ r) →
        n ^ m ≤ k ^ r) := by
  intro Config Move Row Machine k M State stepAt valid n m r a T c count hk hm _ hv hs hp hc hi hd hr
  classical
  apply CutCapacity.joint count hk hm
  · simpa only [List.sum_ofFn] using hr
  intro j
  let L (i : Fin n) (t : ℕ) := ((List.range' t (T i - t)).filter (fun u =>
      decide ((a i u).2.1 = c j+1 ∧ (a i (u+1)).2.1 = c j))).map (fun u => (a i (u+1)).1)
  refine ⟨fun i => L i 0,fun i => by simp [L,count,List.range_eq_range'],?_⟩
  have tail (i : Fin n) (t : ℕ) (h : t < T i) : L i t =
      if (a i t).2.1 = c j+1 ∧ (a i (t+1)).2.1 = c j then
        (a i (t+1)).1 :: L i (t+1) else L i (t+1) := by
    unfold L
    rw [show T i-t = (T i-(t+1))+1 by omega,List.range'_succ,List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> simp
  have seek (i : Fin n) (t : ℕ) (ht : t ≤ T i) (hx : c j < (a i t).2.1) :
      ∃ v, t < v ∧ v ≤ T i ∧ (a i v).2.1 = c j ∧
        L i t = (a i v).1 :: L i v ∧
        ∀ x ≤ c j, (a i t).2.2 x = (a i v).2.2 x := by
    generalize hw : T i-t = d
    induction d generalizing t with
    | zero =>
      obtain rfl : t = T i := by omega
      exact ((hp i).2.trans (hc j)).not_gt hx |>.elim
    | succ d ih =>
      have lt : t < T i := by omega
      have h := (hv i).1 t lt
      dsimp only [stepAt] at h
      generalize he : (if (a i t).2.2 (a i t).2.1 then
        (M (a i t).1).2 else (M (a i t).1).1) = opt at h
      rcases opt with _|⟨w,b,q⟩
      · contradiction
      simp only [Option.map_some,Option.some.injEq] at h
      have stay (x : ℤ) (hz : x ≤ c j) : (a i t).2.2 x = (a i (t+1)).2.2 x := by
        rw [← h]
        dsimp only
        rw [if_neg (show x ≠ (a i t).2.1 by omega)]
      rcases le_or_gt (a i (t+1)).2.1 (c j) with hd'|hd'
      · have hz : (a i (t+1)).2.1 = (a i t).2.1 + (if b then 1 else -1) := by rw [← h]
        have cut : (a i t).2.1 = c j+1 ∧ (a i (t+1)).2.1 = c j := by split at hz <;> omega
        exact ⟨t+1,by omega,lt,cut.2,by rw [tail i t lt,if_pos cut],stay⟩
      obtain ⟨v,htv,hv',hz,hl,hf⟩ := ih (t+1) lt hd' (by omega)
      refine ⟨v,by omega,hv',hz,?_,fun x hz => (stay x hz).trans (hf x hz)⟩
      rw [tail i t lt,if_neg (fun e => hd'.ne e.2.symm),hl]
  intro i l he
  by_contra ne
  have bad (t u : ℕ) (ht : t ≤ T i) (hu : u ≤ T l)
      (hq : (a i t).1 = (a l u).1) (hx : (a i t).2.1 = (a l u).2.1)
      (hy : (a i t).2.1 ≤ c j)
      (hf : ∀ x ≤ c j, (a i t).2.2 x = (a l u).2.2 x)
      (hw : L i t <+: L l u) : False := by
    generalize hz : T i - t = d
    induction d using Nat.strong_induction_on generalizing t u with
    | ind d ih =>
      have stop : stepAt (a i t) = none ↔ stepAt (a l u) = none := by
        dsimp only [stepAt]
        rw [hq,hf _ hy,hx]
        simp
      have lt : t < T i := by
        rcases ht.eq_or_lt with rfl|h
        · rcases hu.eq_or_lt with rfl|h'
          · obtain ⟨x,hl,hne⟩ := hd i l ne j
            exact (hne (hf x hl)).elim
          · have h := ((hv l).1 u h').symm.trans (stop.mp (hv i).2)
            contradiction
        · exact h
      have lu : u < T l := by
        rcases hu.eq_or_lt with rfl|h
        · have h := ((hv i).1 t lt).symm.trans (stop.mpr (hv l).2)
          contradiction
        · exact h
      have b := (hv i).1 t lt
      have f := (hv l).1 u lu
      dsimp only [stepAt] at b f
      rw [hq,hf _ hy,hx] at b
      generalize he' : (if (a l u).2.2 (a l u).2.1 then
        (M (a l u).1).2 else (M (a l u).1).1) = opt at b f
      rcases opt with _|⟨w,mv,q⟩
      · contradiction
      simp only [Option.map_some,Option.some.injEq] at b f
      have eq : (a i (t+1)).2.1 = (a l (u+1)).2.1 := by rw [← b,← f]
      have eqT (x : ℤ) (h : x ≤ c j) : (a i (t+1)).2.2 x = (a l (u+1)).2.2 x := by
        rw [← b,← f]
        dsimp only
        rw [hf x h]
      rw [tail i t lt,tail l u lu,if_neg (by omega),if_neg (by omega)] at hw
      rcases le_or_gt (a i (t+1)).2.1 (c j) with hh|hh
      · exact ih _ (show T i-(t+1) < d by omega) (t+1) (u+1) lt lu
          (by rw [← b,← f]) eq hh eqT hw rfl
      obtain ⟨t',htt,ht',htx,htw,htf⟩ := seek i (t+1) lt hh
      obtain ⟨u',huu,hu',hux,huw,huf⟩ := seek l (u+1) lu (hh.trans_eq eq)
      rw [htw,huw,List.cons_prefix_cons] at hw
      exact ih _ (show T i-t' < d by omega) t' u' ht' hu' hw.1 (htx.trans hux.symm)
        htx.le (fun x h => (htf x h).symm.trans ((eqT x h).trans (huf x h))) hw.2 rfl
  exact bad 0 0 (Nat.zero_le _) (Nat.zero_le _) (hs i l) ((hp i).1.trans (hp l).1.symm)
    ((hp i).1.le.trans (hc j)) (hi i l j) he
