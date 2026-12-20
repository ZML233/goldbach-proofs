import Mathlib
open Finset
/- Generalization of our accepted Hpt18aSiteCut to distinct finite vertex and edge types. -/

namespace CutElimination
variable {n m : ℕ}
private def cap (i j : Fin n) (l u : ℤ) (A : Finset (Fin n)) :=
  (if i ∈ A ∧ j ∉ A then u else 0) - (if i ∉ A ∧ j ∈ A then l else 0)
private def flow (i j : Fin n) (z : ℤ) (A : Finset (Fin n)) :=
  (if i ∈ A then z else 0) - (if j ∈ A then z else 0)

private theorem crossing (i j : Fin n) {a b : ℤ} (h : a ≤ b) (A B : Finset (Fin n)) :
    cap i j a b (A ∪ B) + cap i j a b (A ∩ B) ≤ cap i j a b A + cap i j a b B := by
  by_cases ia : i ∈ A <;> by_cases ib : i ∈ B <;>
    by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
      simp [cap,ia,ib,ja,jb] <;> omega

private theorem flow_add (i j : Fin n) (z : ℤ) (A B : Finset (Fin n)) :
    flow i j z (A ∪ B) + flow i j z (A ∩ B) = flow i j z A + flow i j z B := by
  have each (k : Fin n) :
      (if k ∈ A ∪ B then z else 0) + (if k ∈ A ∩ B then z else 0) =
        (if k ∈ A then z else 0) + (if k ∈ B then z else 0) := by
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
  have := each i
  have := each j
  unfold flow
  omega

set_option maxHeartbeats 1600000 in
private theorem eliminate (V : Finset (Fin n)) (E : Finset (Fin m)) (s t : Fin m → Fin n) (l u : Fin m → ℤ)
    (data : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e)
    (D : Finset (Fin n) → ℤ)
    (modu : ∀ A B, D (A ∪ B) + D (A ∩ B) = D A + D B)
    (cuts : ∀ A ⊆ V, D A ≤ ∑ e ∈ E, cap (s e) (t e) (l e) (u e) A) :
    ∃ f : Fin m → ℤ, (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
      ∀ A ⊆ V, D A ≤ (∑ e ∈ E, flow (s e) (t e) (f e) A) := by
  induction E using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro A ha
    exact cuts A ha
  | @insert e E he ih =>
    obtain ⟨hs,ht,hl⟩ := data e (mem_insert_self _ _)
    have tail (j) (hj : j ∈ E) := data j (mem_insert_of_mem hj)
    let R := fun A => D A - ∑ j ∈ E, cap (s j) (t j) (l j) (u j) A
    have one (A) (ha : A ⊆ V) : R A ≤ cap (s e) (t e) (l e) (u e) A := by
      have h := cuts A ha
      rw [sum_insert he] at h
      exact sub_le_iff_le_add.mpr h
    have two (A B) : R A + R B ≤ R (A ∪ B) + R (A ∩ B) := by
      have h := sum_le_sum (s := E) fun j hj =>
        crossing (s j) (t j) (tail j hj).2.2 A B
      rw [sum_add_distrib,sum_add_distrib] at h
      have m := modu A B
      unfold R
      omega
    let P := V.powerset.filter (fun A => s e ∈ A ∧ t e ∉ A)
    let L := insert (l e) (P.image R)
    have ne : L.Nonempty := ⟨l e,mem_insert_self _ _⟩
    let z := L.max' ne
    have spec (b : ℤ) (le : l e ≤ b)
        (step : ∀ A ⊆ V, s e ∈ A → t e ∉ A → R A ≤ b) : z ≤ b := by
      have hz : z ∈ L := max'_mem L ne
      rcases mem_insert.mp hz with rfl' | h
      · exact rfl'.le.trans le
      obtain ⟨A,hA,eq⟩ := mem_image.mp h
      obtain ⟨ha,i,j⟩ := mem_filter.mp hA
      exact eq ▸ step A (mem_powerset.mp ha) i j
    have lo : l e ≤ z := le_max' L _ (mem_insert_self _ _)
    have up : z ≤ u e := by
      refine spec _ hl ?_
      intro A ha i j
      simpa [cap,i,j] using one A ha
    have next (A) (ha : A ⊆ V) : R A ≤ flow (s e) (t e) z A := by
      have orig := one A ha
      by_cases ia : s e ∈ A
      · by_cases ja : t e ∈ A
        · simpa [cap,flow,ia,ja] using orig
        have h : R A ≤ z := le_max' L _ (mem_insert_of_mem
          (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,ia,ja⟩,rfl⟩))
        simpa [flow,ia,ja] using h
      by_cases ja : t e ∈ A
      · have h : z ≤ -R A := by
          simp [cap,ia,ja] at orig
          refine spec _ (by omega) ?_
          intro B hb ib jb
          have a := one (A ∪ B) (union_subset ha hb)
          have b := one (A ∩ B) (inter_subset_left.trans ha)
          have ab := two A B
          simp [cap,ia,ja,ib,jb] at a b
          omega
        simp [flow,ia,ja]
        omega
      simpa [cap,flow,ia,ja] using orig
    let D' := fun A => D A - flow (s e) (t e) z A
    have modu' (A B) : D' (A ∪ B) + D' (A ∩ B) = D' A + D' B := by
      have h := flow_add (s e) (t e) z A B
      have m := modu A B
      unfold D'
      omega
    have cuts' (A) (ha : A ⊆ V) : D' A ≤ ∑ j ∈ E, cap (s j) (t j) (l j) (u j) A := by
      have h := next A ha
      unfold R at h
      unfold D'
      omega
    obtain ⟨f,hf,eq⟩ := ih tail D' modu' cuts'
    let g := fun j => if j = e then z else f j
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [g] using And.intro lo up
      · simpa [g,ne_of_mem_of_not_mem hj he] using hf j hj
    · intro A ha
      have same : (∑ j ∈ E, flow (s j) (t j) (g j) A) ≥ D' A := by
        refine (eq A ha).trans (le_of_eq ?_)
        symm
        exact sum_congr rfl fun j hj => by simp [g,ne_of_mem_of_not_mem hj he]
      rw [sum_insert he]
      have gh : g e = z := by simp [g]
      rw [gh]
      unfold D' at same
      omega

end CutElimination
open CutElimination
variable {n m : ℕ}
private def P (h : ℤ) := if h = 0 then 0 else h^2 / 4 + 1
private def J (x : ℤ) := x^2 - (if x = 0 then 0 else 1)
private def lo (h : ℤ) := P h - P (h-1)
private def up (h : ℤ) := P (h+1) - P h

private theorem weak (h x : ℤ) : h*x ≤ P h + J x := by
  have z := sq_nonneg (h-2*x)
  have k : 4 * (h*x) ≤ h^2 + 4*x^2 := by linarith
  by_cases a : x = 0
  · simp [P,J,a]
    split <;> have := sq_nonneg h <;> omega
  by_cases b : h = 0
  · simp [P,J,b,a,abs_eq_max_neg]
    have : 1 ≤ x^2 := by
      rcases lt_or_gt_of_ne a with t|t <;> nlinarith
    omega
  unfold P J
  rw [if_neg b,if_neg a]
  omega

set_option maxHeartbeats 1500000 in
private theorem contact (h : ℤ) :
    lo h ≤ up h ∧ ∀ x, lo h ≤ x → x ≤ up h → P h + J x = h*x := by
  by_cases a : h = 0
  · subst h
    refine ⟨by decide,?_⟩
    intro x l u
    change -1 ≤ x at l
    change x ≤ 1 at u
    have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  by_cases b : h-1 = 0
  · have e : h = 1 := by omega
    subst h
    refine ⟨by decide,?_⟩
    intro x l u
    change 1 ≤ x at l
    change x ≤ 1 at u
    have : x = 1 := by omega
    subst x
    decide
  by_cases c : h+1 = 0
  · have e : h = -1 := by omega
    subst h
    refine ⟨by decide,?_⟩
    intro x l u
    change -1 ≤ x at l
    change x ≤ -1 at u
    have : x = -1 := by omega
    subst x
    decide
  unfold lo up P
  rw [if_neg a,if_neg b,if_neg c]
  let k := h / 2
  have e : h = 2*k ∨ h = 2*k+1 := by unfold k; omega
  rcases e with e|e
  · rw [e]
    ring_nf
    refine ⟨by omega,?_⟩
    intro x l u
    have hx : x = k := by omega
    have hk : k ≠ 0 := by omega
    rw [hx]
    unfold J
    rw [if_neg hk]
    ring_nf
    omega
  · rw [e]
    ring_nf
    refine ⟨by omega,?_⟩
    intro x l u
    have hx : x = k ∨ x = k+1 := by omega
    have nz : x ≠ 0 := by omega
    unfold J
    rw [if_neg nz]
    rcases hx with hx|hx <;> rw [hx] <;> ring_nf <;> omega

private def Dv (L R : Fin m → Fin n) (x : Fin m → ℤ) (j : Fin n) :=
  (∑ i, if L i = j then x i else 0) - (∑ i, if R i = j then x i else 0)
private def H (L R : Fin m → Fin n) (u : Fin n → ℤ) (i : Fin m) := u (L i) - u (R i)
private def F (L R : Fin m → Fin n) (b u : Fin n → ℤ) :=
  (∑ i, P (H L R u i)) - ∑ j, b j*u j
private def inc (A : Finset (Fin n)) := fun j => if j ∈ A then (1:ℤ) else 0

private theorem move (L R : Fin m → Fin n) (x : Fin m → ℤ) (u : Fin n → ℤ) :
    (∑ j, Dv L R x j * u j) = ∑ i, H L R u i * x i := by
  unfold Dv H
  simp_rw [← sum_sub_distrib,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [sub_mul,ite_mul,zero_mul]
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
  simp
  ring

private theorem delta (L R : Fin m → Fin n) (u b : Fin n → ℤ) (A : Finset (Fin n)) :
    F L R b (u + inc A) = F L R b u +
      ((∑ i ∈ univ.filter (fun i => L i ∈ A ∧ R i ∉ A), up (H L R u i)) -
       (∑ i ∈ univ.filter (fun i => L i ∉ A ∧ R i ∈ A), lo (H L R u i))) -
      ∑ j ∈ A, b j := by
  have d : (∑ i, P (H L R (u + inc A) i)) =
      (∑ i, P (H L R u i)) +
      ((∑ i ∈ univ.filter (fun i => L i ∈ A ∧ R i ∉ A), up (H L R u i)) -
       (∑ i ∈ univ.filter (fun i => L i ∉ A ∧ R i ∈ A), lo (H L R u i))) := by
    rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : L i ∈ A <;> by_cases c : R i ∈ A <;> simp [H,inc,a,c,up,lo]
    · rw [show u (L i)+1-u (R i) = u (L i)-u (R i)+1 by ring]
    · rw [show u (L i)-(u (R i)+1) = u (L i)-u (R i)-1 by ring]
  have e : (∑ j, b j * (u+inc A) j) = (∑ j, b j * u j) + ∑ j ∈ A, b j := by
    simp only [Pi.add_apply,inc,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold F
  rw [d,e]
  omega


private theorem gap_formula (d b : Fin n → ℤ) (hd : ∑ j, d j = 0) (hb : ∑ j, b j = 0) :
    (∀ A : Finset (Fin n), 2*((∑ j ∈ A, b j) - ∑ j ∈ A, d j) ≤ ∑ j, |d j-b j|) ∧
    ∃ A : Finset (Fin n), 2*((∑ j ∈ A, b j) - ∑ j ∈ A, d j) = ∑ j, |d j-b j| := by
  let f (A : Finset (Fin n)) j := 2*(if j ∈ A then b j-d j else 0) + (d j-b j)
  have eq (A) : 2*((∑ j ∈ A, b j) - ∑ j ∈ A, d j) = ∑ j, f A j := by
    unfold f
    rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_sub_distrib,sum_sub_distrib,hd,hb]
    ring
  constructor
  · intro A
    rw [eq]
    refine sum_le_sum fun j _ => ?_
    rw [abs_eq_max_neg]
    unfold f
    split <;> omega
  · let A := univ.filter fun j => d j < b j
    refine ⟨A,?_⟩
    rw [eq]
    refine sum_congr rfl fun j _ => ?_
    simp only [A,f,mem_filter,mem_univ,true_and,abs_eq_max_neg]
    split <;> omega

private theorem cutflow (L R : Fin m → Fin n) (x : Fin m → ℤ) (A : Finset (Fin n)) :
    (∑ j ∈ A, Dv L R x j) = ∑ i, flow (L i) (R i) (x i) A := by
  unfold Dv
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
  rfl

set_option maxHeartbeats 1900000 in
theorem Conjectures.Goldbach.Hpz28aFlowDefect : (by
  classical
  exact
    let p := fun h : ℤ => if h = 0 then (0 : ℤ) else h^2 / 4 + 1
    ∀ (n m : ℕ) (L R : Fin m → Fin n) (b u : Fin n → ℤ),
      let cost := fun w : Fin n → ℤ =>
        (∑ i, p (w (L i) - w (R i))) - ∑ j, b j * w j
      let step := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : ℤ) else 0
      let D := fun (x : Fin m → ℤ) (j : Fin n) =>
        (∑ i, if L i = j then x i else 0) - (∑ i, if R i = j then x i else 0)
      let h := fun i => u (L i) - u (R i)
      let ok := fun x : Fin m → ℤ => ∀ i,
        p (h i) - p (h i - 1) ≤ x i ∧ x i ≤ p (h i + 1) - p (h i)
      let err := fun x => ∑ j, |D x j - b j|
      let gain := fun S => cost u - cost (u + step S)
      (∑ j, b j) = 0 →
      ∃ x S, ok x ∧ err x = 2 * gain S ∧
        (∀ y, ok y → err x ≤ err y) ∧ (∀ T, gain T ≤ gain S)) := by
  classical
  intro p n m L R b u cost step D h ok err gain hb
  let a := fun i => lo (h i)
  let c := fun i => up (h i)
  have data : ∀ e ∈ univ, L e ∈ univ ∧ R e ∈ univ ∧ a e ≤ c e :=
    fun e _ => ⟨mem_univ _,mem_univ _,(contact (h e)).1⟩
  have eq (A) : gain A = (∑ j ∈ A, b j) - ∑ i, cap (L i) (R i) (a i) (c i) A := by
    change F L R b u - F L R b (u + inc A) = _
    rw [delta,sum_filter,sum_filter,← sum_sub_distrib]
    change F L R b u - (F L R b u + (∑ i, cap (L i) (R i) (a i) (c i) A) - ∑ j ∈ A, b j) = _
    omega
  have mass (y) : (∑ j, D y j) = 0 := by
    change (∑ j, Dv L R y j) = 0
    rw [cutflow]
    simp [flow]
  have lower (y) (hy : ok y) (A) : 2 * gain A ≤ err y := by
    have g : (∑ j ∈ A, D y j) ≤ ∑ i, cap (L i) (R i) (a i) (c i) A := by
      change (∑ j ∈ A, Dv L R y j) ≤ _
      rw [cutflow]
      refine sum_le_sum fun i _ => ?_
      have hl : a i ≤ y i := (hy i).1
      have hu : y i ≤ c i := (hy i).2
      by_cases hi : L i ∈ A <;> by_cases hj : R i ∈ A <;> simp [cap,flow,hi,hj,hl,hu]
    have bd := (gap_formula (D y) b (mass y) hb).1 A
    rw [eq]
    unfold err
    omega
  obtain ⟨S,_,hs⟩ := univ.exists_max_image gain ⟨∅,mem_univ _⟩
  have best (A) : gain A ≤ gain S := hs A (mem_univ _)
  let B := fun A : Finset (Fin n) => (∑ j ∈ A, b j) - gain S
  have add (A A' : Finset (Fin n)) : B (A ∪ A') + B (A ∩ A') = B A + B A' := by
    have e : (∑ i ∈ A ∪ A', b i) + (∑ i ∈ A ∩ A', b i) = (∑ i ∈ A, b i) + ∑ i ∈ A', b i := sum_union_inter
    unfold B
    omega
  have cuts (A) (_ : A ⊆ univ) : B A ≤ ∑ i, cap (L i) (R i) (a i) (c i) A := by
    have hh := best A
    rw [eq A] at hh
    unfold B
    omega
  obtain ⟨x,hx,fx⟩ := eliminate univ univ L R a c data B add cuts
  have good : ok x := fun i => hx i (mem_univ i)
  have upper : err x ≤ 2 * gain S := by
    obtain ⟨A,he⟩ := (gap_formula (D x) b (mass x) hb).2
    have hA := fx A (subset_univ _)
    rw [← cutflow] at hA
    change (∑ j ∈ A, b j) - gain S ≤ ∑ j ∈ A, D x j at hA
    unfold err
    omega
  exact ⟨x,S,good,le_antisymm upper (lower x good S),
    fun y hy => upper.trans (lower y hy S),best⟩
