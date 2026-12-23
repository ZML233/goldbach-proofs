import Mathlib

import Conjectures.CenterManuscripts.QuadMissingPrefix
namespace SquareWindow
open CanonicalQuadruple Finset

lemma third : Q 3 1 := by
  obtain ⟨A,B,hA,hi,hg,hr⟩ :=
    (Conjectures.CenterManuscripts.QuadCanonicalClassification 3 (by decide)).mpr
      ⟨by decide,by decide,Or.inl ⟨1,rfl⟩⟩ 1 (by decide) ⟨1,by decide⟩
  exact ⟨A,B,hA,hi,fun g hd h => hg g (by exact_mod_cast hd) h,hr⟩

lemma odd_solutions (p : ℤ) (hp : 2 ≤ p) : Solution (2*(2*p+1)) 1 := by
  let u := (p+1)^2
  let v := p^2
  let r := -p*(p+1)
  have e : arr u v r = ![u,v,(2*p+1)^2,1] := by
    funext i
    fin_cases i <;> simp [arr,u,v,r] <;> ring
  have hv : 1 < v := by dsimp [v];nlinarith
  have hu : v < u := by dsimp [v,u];nlinarith
  have hw : u < (2*p+1)^2 := by dsimp [u];nlinarith
  have hn : ∀ i, arr u v r i ≠ 0 := by
    rw [e]
    intro i
    fin_cases i <;> norm_num <;> omega
  have hi : Function.Injective (arr u v r) := by
    rw [e]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num <;> omega
  have cp : IsCoprime (p+1) p := ⟨1,-1,by ring⟩
  exact build _ _ u v r (-2*p) (-2*p-2) (2*p+1) (-1) hn hi cp.pow
    (by dsimp [u,v,r];ring) (by dsimp [u,v,r];ring) (by ring)
    (by dsimp [u,v];ring) (by ring)

lemma one_iff {m : ℕ} (hm : 0 < m) :
    good m 1 ↔ (1 < m ∧ m % 2=1) ∨ 8 ∣ m := by
  constructor
  · intro h
    have := first hm (by simpa using h 1 le_rfl le_rfl)
    tauto
  · intro h z hz hzt
    have : z=1 := by omega
    subst z
    rcases h with h|h
    · change Q m 1
      by_cases he : m=3
      · rw [he];exact third
      have hp : 2 ≤ (m:ℤ)/2 := by omega
      unfold Q
      convert odd_solutions _ hp using 1
      omega
    · exact sufficient hm (by omega)

lemma two_iff {m : ℕ} (hm : 0 < m) : good m 2 ↔ 16 ∣ m := by
  refine ⟨first_two hm le_rfl,?_⟩
  intro h z hz ht
  interval_cases z <;> exact sufficient hm (by omega)

def step (t : ℕ) := 8 * (Icc 1 t).lcm id / 3

lemma mul_lcm {t : ℕ} (ht : 3 ≤ t) :
    8 * (Icc 1 t).lcm id = 3 * step t := by
  have h : 3 ∣ (Icc 1 t).lcm id :=
    Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨by decide,ht⟩)
  exact (Nat.mul_div_cancel' (h.mul_left 8)).symm

lemma all_iff {m t : ℕ} (ht : 3 ≤ t) : allDiv m t ↔ step t ∣ m := by
  have h : allDiv m t ↔ 8 * (Icc 1 t).lcm id ∣ 3*m := by
    constructor
    · intro hs
      have h8 : 8 ∣ 3*m := by simpa using hs 1 le_rfl (by omega)
      obtain ⟨a,e⟩ := h8
      rw [e]
      apply mul_dvd_mul_left
      apply Finset.lcm_dvd
      intro k hk
      have hh := hs k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      rw [e] at hh
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) hh
    · intro hd k hk hkt
      have h : k ∣ (Icc 1 t).lcm id := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hk,hkt⟩)
      exact (mul_dvd_mul_left 8 h).trans hd
  rw [h,mul_lcm ht,mul_dvd_mul_iff_left (by decide : (3:ℕ)≠0)]
end SquareWindow
namespace SquareWindow
open Finset
noncomputable section
open scoped Classical
def count (X : ℕ) (p : ℕ → Prop) := ((Icc 1 X).filter p).card

lemma count_eq (X : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    count X p = ((Icc 1 X).filter p).card := by
  unfold count
  congr 1
  exact congrArg (fun d => @Finset.filter ℕ p d (Icc 1 X)) (Subsingleton.elim _ _)

lemma count_congr (X : ℕ) {p q : ℕ → Prop} (h : ∀ m, 0 < m → (p m ↔ q m)) :
    count X p = count X q := by
  unfold count
  exact congrArg Finset.card (filter_congr (fun m hm => h m (mem_Icc.mp hm).1))

lemma count_union (X : ℕ) (p q : ℕ → Prop) (h : ∀ m, p m → q m → False) :
    count X (fun m => p m ∨ q m) = count X p + count X q := by
  rw [count_eq, count_eq, count_eq]
  have e : (Icc 1 X).filter (fun m => p m ∨ q m) =
      (Icc 1 X).filter p ∪ (Icc 1 X).filter q := by
    ext m; simp only [mem_filter,mem_union];tauto
  rw [e, card_union_of_disjoint]
  exact disjoint_left.mpr fun m hp hq => h m (mem_filter.mp hp).2 (mem_filter.mp hq).2

lemma count_mult (X n : ℕ) : count X (fun m => n ∣ m) = X/n := by
  unfold count
  rw [← Nat.card_multiples']
  apply congrArg Finset.card
  ext m
  simp only [mem_filter,mem_Icc,mem_range]
  omega

lemma count_single (X n : ℕ) (hn : 0 < n) (p : Prop) [Decidable p] :
    count X (fun m => m=n ∧ p) = if p ∧ n ≤ X then 1 else 0 := by
  rw [count_eq]
  split
  next h =>
    have e : (Icc 1 X).filter (fun m => m=n ∧ p) = {n} := by
      ext m
      simp only [mem_filter,mem_Icc,mem_singleton]
      exact ⟨fun h => h.2.1,by rintro rfl;exact ⟨⟨hn,h.2⟩,rfl,h.1⟩⟩
    rw [e,card_singleton]
  next h =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨hmem,rfl,hp⟩ := mem_filter.mp hm
    exact h ⟨hp,(mem_Icc.mp hmem).2⟩

lemma count_odd (X : ℕ) : count X (fun m => 1 < m ∧ m % 2=1) = (X-1)/2 := by
  rw [count_eq]
  have eq : (Icc 1 X).filter (fun m => 1 < m ∧ m % 2=1) =
      (Icc 1 ((X-1)/2)).image (fun i => 2*i+1) := by
    ext m
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · intro h
      exact ⟨m/2,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [eq, card_image_of_injective _ (by intro a b h;dsimp at h;omega), Nat.card_Icc]
  omega

lemma tail_zero (X : ℕ) : count X (fun m => good m 0) = X := by
  rw [count_congr X (q:=fun _ => True) (by
    intro m _
    exact iff_true_intro (by intro z hz ht; omega))]
  simp [count]

lemma tail_one (X : ℕ) : count X (fun m => good m 1) = (X-1)/2 + X/8 := by
  rw [count_congr X (q:=fun m => (1 < m ∧ m % 2=1) ∨ 8 ∣ m) (fun _ h => one_iff h),
    count_union X (fun m => 1 < m ∧ m % 2=1) (fun m => 8 ∣ m)
      (by intro m h e;omega),count_odd,count_mult]

lemma tail_two (X : ℕ) : count X (fun m => good m 2) = X/16 := by
  rw [count_congr X (q:=fun m => 16 ∣ m) (fun _ h => two_iff h),count_mult]

lemma tail_many (X t : ℕ) (ht : 3 ≤ t) :
    count X (fun m => good m t) = X / step t +
      (if t = 8 ∧ 1120 ≤ X then 1 else 0) +
      (if 8 ≤ t ∧ t ≤ 10 ∧ 3360 ≤ X then 1 else 0) := by
  let p := fun m => step t ∣ m
  let q := fun m : ℕ => m=1120 ∧ t=8
  let r := fun m : ℕ => m=3360 ∧ 8 ≤ t ∧ t ≤ 10
  have eq : count X (fun m => good m t) = count X (fun m => p m ∨ q m ∨ r m) := by
    apply count_congr
    intro m hm
    rw [prefix_iff m t hm (by omega), all_iff ht]
  have h : ∀ m, p m → q m ∨ r m → False := by
    intro m hm he
    have hs := (all_iff ht).mpr hm
    have t8 : 8 ≤ t := by unfold q r at he;omega
    have h8 := hs 8 (by decide) t8
    rcases he with hq | hr
    · rw [hq.1] at h8;exact (by decide : ¬(8:ℕ)*8 ∣ 3*1120) h8
    · rw [hr.1] at h8;exact (by decide : ¬(8:ℕ)*8 ∣ 3*3360) h8
  rw [eq, count_union X p (fun m => q m ∨ r m) h,
    count_union X q r (by intro m hq hr;unfold q at hq;unfold r at hr;omega)]
  unfold p q r
  rw [count_mult,count_single X 1120 (by decide) (t=8),
    count_single X 3360 (by decide) (8 ≤ t ∧ t ≤ 10),←add_assoc]
  simp only [and_assoc]
end
end SquareWindow

theorem Conjectures.CenterManuscripts.QuadExactTails : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ g : ℕ, g ∣ 2*m → (∀ i, g ∣ (A i).natAbs) → g = 1) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); let good := fun (m t : ℕ) => ∀ z : ℕ, 1 ≤ z → z ≤ t → Q m ((z:ℤ)^2); let B := fun X t : ℕ => ((Finset.Icc 1 X).filter fun m => good m t).card; ∀ X : ℕ, 1 ≤ X → B X 0 = X ∧ B X 1 = (X-1)/2+X/8 ∧ B X 2 = X/16 ∧ ∀ t : ℕ, 3 ≤ t → B X t = X/(8*(Finset.Icc 1 t).lcm id/3) + (if t = 8 ∧ 1120 ≤ X then 1 else 0) + (if 8 ≤ t ∧ t ≤ 10 ∧ 3360 ≤ X then 1 else 0)) := by
  classical
  intro Q good B X _hX
  have qe (n : ℕ) (b : ℤ) : Q n b ↔ SquareWindow.Q n b := by
    constructor
    · rintro ⟨A,B,hA,hi,hg,hr⟩
      exact ⟨A,B,hA,hi,fun g hd h => hg g (by exact_mod_cast hd) h,hr⟩
    · rintro ⟨A,B,hA,hi,hg,hr⟩
      exact ⟨A,B,hA,hi,fun g hd h => hg g (by exact_mod_cast hd) h,hr⟩
  have be (t : ℕ) : B X t = SquareWindow.count X (fun m => SquareWindow.good m t) := by
    unfold B SquareWindow.count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro m _
    constructor
    · exact fun h z hz hzt => (qe _ _).mp (h z hz hzt)
    · exact fun h z hz hzt => (qe _ _).mpr (h z hz hzt)
  exact ⟨(be 0).trans (SquareWindow.tail_zero X),
    (be 1).trans (SquareWindow.tail_one X),
    (be 2).trans (SquareWindow.tail_two X),
    fun t ht => (be t).trans (SquareWindow.tail_many X t ht)⟩
