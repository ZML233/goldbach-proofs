import Mathlib
open Finset

private theorem improve (a b c d : ℤ) (eq : a+b = c+d) (close : |c-d| ≤ 1) :
    c^2 + d^2 ≤ a^2 + b^2 ∧ (1 < |a-b| → c^2 + d^2 < a^2 + b^2) := by
  have e : (a+b)^2 = (c+d)^2 := congrArg (fun t : ℤ => t^2) eq
  have h : c-d = -1 ∨ c-d = 0 ∨ c-d = 1 := by
    obtain ⟨l,u⟩ := abs_le.mp close
    omega
  have k : (c-d)^2 ≤ 1 := by rcases h with h|h|h <;> rw [h] <;> decide
  have strict : 1 ≤ |a-b| → 1 ≤ (a-b)^2 := by
    intro t
    rcases le_abs.mp t with t|t <;> nlinarith
  constructor
  · by_cases n : 1 ≤ |a-b|
    · linarith [strict n]
    have s : a=b := by
      have m := abs_lt.mp (lt_of_not_ge n)
      omega
    have : c = a ∧ d = a := by omega
    rw [s,this.1,this.2,s]
  · intro n
    have hh : 1 < (a-b)^2 := by
      rcases lt_abs.mp n with t|t <;> nlinarith
    linarith

private theorem changePair {n : ℕ} (p q : Fin n) (hp : p ≠ q)
    (f g : Fin n → ℤ) (same : ∀ j, j ≠ p → j ≠ q → f j = g j) :
    (∑ j, g j) = (∑ j, f j) - (f p + f q) + (g p + g q) := by
  have e : (∑ j ∈ (univ.erase p).erase q, f j) = ∑ j ∈ (univ.erase p).erase q, g j :=
    sum_congr rfl fun j hj => same j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
  have hq : q ∈ univ.erase p := mem_erase.mpr ⟨Ne.symm hp,mem_univ _⟩
  rw [← add_sum_erase _ g (mem_univ p),← add_sum_erase _ f (mem_univ p),
      ← add_sum_erase _ g hq,← add_sum_erase _ f hq,e]
  ring

private theorem shift_layers {n : ℕ} (hn : 0 < n) (r : Fin n) (g : Fin n → ℤ)
    (close : ∀ j, |g r - g j| ≤ 1) (x : ℚ) (link : (∑ j, (g j:ℚ)) = n*x) :
    |(g r:ℚ) - x| < 1 := by
  have hn' : (0:ℚ) < n := by positivity
  have rel (j) : |(g r:ℚ) - g j| ≤ 1 := by exact_mod_cast close j
  have h : (∑ j, |(g r:ℚ) - g j|) < ∑ _ : Fin n, (1:ℚ) :=
    sum_lt_sum (fun j _ => rel j) ⟨r,mem_univ _,by simp⟩
  have w := (abs_sum_le_sum_abs (fun j => (g r:ℚ) - g j) univ).trans_lt h
  rw [sum_sub_distrib,link] at w
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sub,
    abs_mul,abs_of_pos hn'] at w
  exact lt_of_mul_lt_mul_left (by simpa using w : (n:ℚ)*|(g r:ℚ) - x| < n*1) hn'.le

private theorem clearDen (E : Finset ℕ) (x : ℕ → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ X : ℕ → ℤ, ∀ i ∈ E, (X i:ℚ) = n*x i := by
  let n := ∏ i ∈ E, (x i).den
  have h (i : ℕ) : ∃ z : ℤ, i ∈ E → (z:ℚ) = n*x i := by
    by_cases hi : i ∈ E
    · obtain ⟨k,hk⟩ : (x i).den ∣ n := dvd_prod_of_mem _ hi
      refine ⟨(k:ℤ) * (x i).num,fun _ => ?_⟩
      rw [hk]
      push_cast
      rw [← Rat.den_mul_eq_num]; ring
    exact ⟨0,fun h => (hi h).elim⟩
  choose X hx using h
  exact ⟨n,prod_pos fun i _ => (x i).den_pos,X,hx⟩

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Hpu18aExactSign : (by
  classical
  exact
    ∀ (E : Finset ℕ) (F : Finset (Finset ℕ)),
      (∀ A ∈ F, A ⊆ E) →
      (  ∀ S ⊆ E, ∃ c : ℕ → ℤ, (∀ i ∈ S, |c i| = 1) ∧
        ∀ A ∈ F, |∑ i ∈ A ∩ S, c i| ≤ 1) →
      ∀ x : ℕ → ℚ,
      ∃ y : ℕ → ℤ, (∀ i ∈ E, |(y i : ℚ) - x i| < 1) ∧
      ∀ A ∈ F, |∑ i ∈ A, ((y i : ℚ) - x i)| < 1) := by
  classical
  intro E F sub sign x
  obtain ⟨n,hn,X,Xeq⟩ := clearDen E x
  let r : Fin n := ⟨0,hn⟩
  let C := F ∪ E.image (fun i => ({i} : Finset ℕ))
  have side (A) (ha : A ∈ C) : A ⊆ E := by
    rcases mem_union.mp ha with h|h
    · exact sub A h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact singleton_subset_iff.mpr hi
  let row := fun (v : ℕ → ℤ) (A : Finset ℕ) => ∑ i ∈ A, v i
  let valid := fun Y : Fin n → ℕ → ℤ => ∀ i ∈ E, (∑ j, Y j i) = X i
  let cost := fun (Y : Fin n → ℕ → ℤ) (A : Finset ℕ) => ∑ j, (row (Y j) A)^2
  let P := fun z : ℤ => ∃ Y, valid Y ∧ (∑ A ∈ C, cost Y A) = z
  have existsY : ∃ z, P z := by
    let Y := fun (j : Fin n) (i : ℕ) => if j = r then X i else 0
    exact ⟨_,Y,fun i _ => by simp [Y],rfl⟩
  have bdd : ∃ b, ∀ z, P z → b ≤ z := by
    refine ⟨0,?_⟩
    rintro z ⟨Y,_,rfl⟩
    exact sum_nonneg fun A _ => sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨z,⟨Y,vy,cz⟩,best⟩ := Int.exists_least_of_bdd bdd existsY
  have pair (A) (ha : A ∈ C) (p q : Fin n) : |row (Y p) A - row (Y q) A| ≤ 1 := by
    by_contra! bad
    have ne : p ≠ q := by intro he; simp [he] at bad
    let a := fun i => Y p i + Y q i
    let S := E.filter (fun i => a i % 2 ≠ 0)
    obtain ⟨c,hc,cf⟩ := sign S (filter_subset _ _)
    let d := fun i => if i ∈ S then c i else 0
    have small (B) (hb : B ∈ C) : |row d B| ≤ 1 := by
      unfold row d
      rw [← sum_filter,filter_mem_eq_inter]
      rcases mem_union.mp hb with h|h
      · exact cf B h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      by_cases h : i ∈ S
      · simpa [inter_eq_left.mpr (singleton_subset_iff.mpr h)] using (hc i h).le
      have e : ({i} : Finset ℕ) ∩ S = ∅ := by ext j; by_cases e : j=i <;> simp [e,h]
      simp [e]
    let v := fun i => (a i + d i) / 2
    let w := fun i => a i - v i
    have sum (i) : Y p i + Y q i = v i + w i := by unfold w a; omega
    have diff (i) (hi : i ∈ E) : v i - w i = d i := by
      unfold w v
      by_cases h : i ∈ S
      · have s := (mem_filter.mp h).2
        have l : c i = 1 ∨ c i = -1 := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (hc i h)
        rw [show d i = c i by simp [d,h]]
        omega
      · have ev : a i % 2 = 0 := by by_contra u; exact h (mem_filter.mpr ⟨hi,u⟩)
        rw [show d i = 0 by simp [d,h]]
        omega
    let Z := fun j => if j = p then v else if j = q then w else Y j
    have zp : Z p = v := by simp [Z]
    have zq : Z q = w := by simp [Z,Ne.symm ne]
    have same (j) (l : j ≠ p) (m : j ≠ q) : Z j = Y j := by simp [Z,l,m]
    have vz : valid Z := by
      intro i hi
      rw [changePair p q ne (fun j => Y j i) (fun j => Z j i)
        (fun j l m => by rw [same j l m])]
      rw [zp,zq,vy i hi,sum i]
      omega
    have gain (B) (hb : B ∈ C) :
        cost Z B ≤ cost Y B ∧ (1 < |row (Y p) B - row (Y q) B| → cost Z B < cost Y B) := by
      have e : row (Y p) B + row (Y q) B = row v B + row w B := by
        unfold row
        rw [← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum i
      have l : row v B - row w B = row d B := by
        unfold row
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i hi => diff i (side B hb hi)
      have t := improve _ _ _ _ e (by rw [l]; exact small B hb)
      unfold cost
      rw [changePair p q ne (fun j => row (Y j) B ^ 2) (fun j => row (Z j) B ^ 2)
        (fun j k m => by rw [same j k m]),zp,zq]
      omega
    have lt := sum_lt_sum (s:=C) (fun B hb => (gain B hb).1) ⟨A,ha,(gain A ha).2 bad⟩
    exact lt.not_ge (cz.trans_le (best _ ⟨Z,vz,rfl⟩))
  have rounded (A) (ha : A ∈ C) : |∑ i ∈ A, ((Y r i:ℚ) - x i)| < 1 := by
    have link : (∑ j, (row (Y j) A:ℚ)) = n * ∑ i ∈ A, x i := by
      unfold row
      push_cast
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have e := side A ha hi
      rw [← Xeq i e,← vy i e]
      push_cast
      rfl
    have h := shift_layers hn r (fun j => row (Y j) A) (pair A ha r) _ link
    simpa [row,sum_sub_distrib] using h
  refine ⟨Y r,?_,fun A ha => rounded A (mem_union_left _ ha)⟩
  intro i hi
  simpa using rounded {i} (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
