import Conjectures.Goldbach.TmAdaptiveMemoryReturnBudget.Pack
open Finset
set_option maxHeartbeats 1300000 in

theorem Conjectures.Goldbach.TmAdaptiveMemoryReturnBudget : (by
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
      ∀ (n m h B R : ℕ) (a : Fin n → ℕ → State) (T : Fin n → ℕ)
        (c : Fin m → ℤ) (pos : Fin h → ℤ) (E : Fin m → ℤ → Prop)
        (live : Fin n → Fin m → List ℤ),
        let returns := fun (i : Fin n) (j : Fin m) =>
          ((List.range (T i)).filter (fun t =>
            decide ((a i t).2.1 = c j + 1 ∧ (a i (t + 1)).2.1 = c j))).length
        2 ≤ k → 0 < m → Function.Injective c →
        (∀ i, valid (a i) (T i)) →
        (∀ i, ∃ l, (a i 0).2.1 = pos l) →
        (∀ i j, (a i 0).2.1 ≤ c j ∧ (a i (T i)).2.1 ≤ c j) →
        (∀ j x, E j x → x ≤ c j) →
        (∀ i l j x, E j x → (a i 0).2.2 x = (a l 0).2.2 x) →
        (∀ i l, i ≠ l → ∀ j, ∃ x, E j x ∧ (a i (T i)).2.2 x ≠ (a l (T l)).2.2 x) →
        (∀ i j t, t ≤ T i → (a i t).2.1 ≤ c j → ¬ E j (a i t).2.1 →
          (a i t).2.1 ∈ live i j) →
        (∀ i, (List.ofFn (fun j => (live i j).length)).sum ≤ B) →
        (∀ i, (List.ofFn (fun j => returns i j)).sum ≤ R) →
        n ^ m ≤ (k * h) ^ m * 2 ^ B * k ^ R) := by
  classical
  intro Config Move Row Machine k M State stepAt valid n m h B R a T c pos E live count hk hm _ hv hpos hp he ht hd hl hb hr
  choose p hp' using hpos
  let z : ℝ := 1/(k:ℝ)
  let y : ℝ := 1/2
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hz : 0 ≤ z := by unfold z;positivity
  have hz1 : z ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (by omega : 1 ≤ k))
  have hy : 0 ≤ y := by unfold y;norm_num
  have hy1 : y ≤ 1 := by unfold y;norm_num
  let f (i : Fin n) (j : Fin m) := y^(live i j).length * z^(count i j)
  have col (j : Fin m) : ∑ i, f i j ≤ (k:ℝ)*h := by
    let w := fun i : Fin n =>
      ((List.range (T i)).filter (fun t =>
            decide ((a i t).2.1 = c j + 1 ∧ (a i (t + 1)).2.1 = c j))).map
              (fun t => (a i (t+1)).1)
    let S (i : Fin n) := (live i j).toFinset
    have hc := Adaptive.cross k M n (c j) a T (E j) S hv (fun i => hp i j) (he j)
      (fun i l => ht i l j) (fun i l h => hd i l h j)
      (fun i t h1 h2 h3 => List.mem_toFinset.mpr (hl i j t h1 h2 h3))
    have pack := Adaptive.packing hk S (fun i => (a i 0).2.2)
      (fun i => ((a i 0).1,p i)) w (by
        intro i l hne eq hfix
        have ee : p i = p l := congrArg Prod.snd eq
        exact hc i l hne (Prod.mk.inj eq).1 (by rw [hp' i,hp' l,ee]) hfix)
    refine le_trans (sum_le_sum ?_) pack
    intro i _
    have hlw : (w i).length = count i j := by simp only [w,count,List.length_map]
    rw [hlw]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hy hy1 (live i j).toFinset_card_le) (pow_nonneg hz _)
  let G := (y^B * z^R)^((m:ℝ)⁻¹)
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have row (i : Fin n) : G ≤ (∑ j, f i j) / m := by
    have u := Real.geom_mean_le_arith_mean (univ : Finset (Fin m)) (fun _ => 1)
      (f i) (fun _ _ => zero_le_one)
      (by simpa using hmp) (fun j _ => by unfold f;positivity)
    simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at u
    refine le_trans ?_ u
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    unfold f
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    exact mul_le_mul (pow_le_pow_of_le_one hy hy1 (by simpa only [List.sum_ofFn] using hb i))
      (pow_le_pow_of_le_one hz hz1 (by simpa only [List.sum_ofFn] using hr i))
      (pow_nonneg hz _) (pow_nonneg hy _)
  have hh : (n:ℝ)*G ≤ (k:ℝ)*h := by
    have hs := sum_le_sum (s:=univ) (fun i _ => row i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div,sum_comm] at hs
    refine hs.trans ((div_le_iff₀ hmp).mpr ?_)
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _ => col j)
  have hpw := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*G by unfold G;positivity) hh m
  unfold G at hpw
  rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at hpw
  unfold y z at hpw
  rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm,one_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),← mul_assoc] at hpw
  exact_mod_cast hpw
