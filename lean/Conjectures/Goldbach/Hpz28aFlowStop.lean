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
    (D : Finset (Fin n) → ℤ) (zero : D ∅ = 0) (full : D V = 0)
    (modu : ∀ A B, D (A ∪ B) + D (A ∩ B) = D A + D B)
    (cuts : ∀ A ⊆ V, D A ≤ ∑ e ∈ E, cap (s e) (t e) (l e) (u e) A) :
    ∃ f : Fin m → ℤ, (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
      ∀ A ⊆ V, (∑ e ∈ E, flow (s e) (t e) (f e) A) = D A := by
  induction E using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro A ha
    have x := cuts A ha
    have y := cuts (V \ A) sdiff_subset
    have m := modu A (V \ A)
    have e : A ∪ (V \ A) = V := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun a => ha a) And.left,fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩⟩
    have i : A ∩ (V \ A) = ∅ := by ext; simp
    rw [e,i,zero,full] at m
    rw [sum_empty] at x y ⊢
    omega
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
    have zero' : D' ∅ = 0 := by simp [D',zero,flow]
    have full' : D' V = 0 := by simp [D',full,flow,hs,ht]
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
    obtain ⟨f,hf,eq⟩ := ih tail D' zero' full' modu' cuts'
    let g := fun j => if j = e then z else f j
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [g] using And.intro lo up
      · simpa [g,ne_of_mem_of_not_mem hj he] using hf j hj
    · intro A ha
      have same : (∑ j ∈ E, flow (s j) (t j) (g j) A) = D' A := by
        rw [← eq A ha]
        exact sum_congr rfl fun j hj => by simp [g,ne_of_mem_of_not_mem hj he]
      rw [sum_insert he,same]
      simp [D',g]

end CutElimination
open CutElimination
variable {n m : ℕ}
set_option maxHeartbeats 1000000 in
private theorem siteCut : (by
  classical
  exact
    ∀ (V : Finset (Fin n)) (E : Finset (Fin m)) (s t : Fin m → Fin n) (l u : Fin m → ℤ) (b : Fin n → ℤ),
      (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e) →
      let ok := fun f : Fin m → ℤ =>
        (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
        ∀ i ∈ V, (∑ e ∈ E.filter (fun e => s e = i), f e) -
          (∑ e ∈ E.filter (fun e => t e = i), f e) = b i

      (∑ i ∈ V, b i) = 0 →
      ((∃ f, ok f) ↔
        (∀ A ⊆ V, (∑ i ∈ A, b i) ≤
          (∑ e ∈ E.filter (fun e => s e ∈ A ∧ t e ∉ A), u e) -
          (∑ e ∈ E.filter (fun e => s e ∉ A ∧ t e ∈ A), l e)))) := by
  classical
  intro V E s t l u b data ok tot
  have event (A : Finset (Fin n)) :
      (∑ e ∈ E.filter (fun e => s e ∈ A ∧ t e ∉ A), u e) -
        (∑ e ∈ E.filter (fun e => s e ∉ A ∧ t e ∈ A), l e) =
        ∑ e ∈ E, cap (s e) (t e) (l e) (u e) A := by
    rw [sum_filter,sum_filter,← sum_sub_distrib]; rfl
  constructor
  · rintro ⟨f,hf,bal⟩ A ha
    rw [event]
    have eq : (∑ i ∈ A, b i) = ∑ e ∈ E, flow (s e) (t e) (f e) A := by
      calc
        _ = ∑ i ∈ A, ((∑ e ∈ E.filter (fun e => s e = i), f e) -
             (∑ e ∈ E.filter (fun e => t e = i), f e)) :=
          sum_congr rfl fun i hi => (bal i (ha hi)).symm
        _ = _ := by
          simp_rw [sum_filter,← sum_sub_distrib]
          rw [sum_comm]
          refine sum_congr rfl fun e he => ?_
          rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
          rfl
    rw [eq]
    refine sum_le_sum fun e he => ?_
    obtain ⟨h1,h2⟩ := hf e he
    by_cases i : s e ∈ A <;> by_cases j : t e ∈ A <;> simp [flow,cap,i,j,h1,h2]
  · intro h
    obtain ⟨f,hf,bal⟩ := eliminate V E s t l u data (fun A => ∑ i ∈ A, b i)
      (by simp) tot (fun A B => sum_union_inter) (by
        intro A ha; rw [← event]; exact h A ha)
    refine ⟨f,hf,?_⟩
    intro i hi
    have H := bal {i} (singleton_subset_iff.mpr hi)
    simpa only [sum_filter,← sum_sub_distrib,flow,mem_singleton,sum_singleton] using H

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

private theorem local_flow (L R : Fin m → Fin n) (u b : Fin n → ℤ)
    (h : (∑ j, b j) = 0) (best : ∀ A, F L R b u ≤ F L R b (u + inc A)) :
    ∃ x, Dv L R x = b ∧ F L R b u + (∑ i, J (x i)) = 0 := by
  let v := H L R u
  let a := fun i => lo (v i)
  let c := fun i => up (v i)
  have data : ∀ e ∈ univ, L e ∈ univ ∧ R e ∈ univ ∧ a e ≤ c e :=
    fun e _ => ⟨mem_univ _,mem_univ _,(contact (v e)).1⟩
  have cuts := siteCut univ univ L R a c b data h
  obtain ⟨x,hx,eq⟩ := cuts.mpr (by
    intro A _
    have t := best A
    rw [delta] at t
    unfold a c v
    omega)
  have bal : Dv L R x = b := by
    funext j
    simpa only [Dv,sum_filter] using eq j (mem_univ _)
  refine ⟨x,bal,?_⟩
  have val : (∑ i, P (v i)) + ∑ i, J (x i) = ∑ j, b j*u j := by
    rw [← bal,move,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (contact (v i)).2 _ (hx i (mem_univ _)).1 (hx i (mem_univ _)).2
  unfold F
  unfold v at val
  omega

private theorem lower (L R : Fin m → Fin n) (x : Fin m → ℤ) (w : Fin n → ℤ) :
    0 ≤ F L R (Dv L R x) w + ∑ i, J (x i) := by
  have h := sum_le_sum (s := univ) fun i _ => weak (H L R w i) (x i)
  rw [sum_add_distrib] at h
  unfold F
  rw [move]
  omega

set_option maxHeartbeats 1300000 in
theorem Conjectures.Goldbach.Hpz28aFlowStop : (by
  classical
  exact
    let p := fun h : ℤ => if h = 0 then (0 : ℤ) else h^2 / 4 + 1
    ∀ (n m : ℕ) (L R : Fin m → Fin n) (b u : Fin n → ℤ),
      let cost := fun w : Fin n → ℤ =>
        (∑ i, p (w (L i) - w (R i))) - ∑ j, b j * w j
      let D := fun (x : Fin m → ℤ) (j : Fin n) =>
        (∑ i, if L i = j then x i else 0) - (∑ i, if R i = j then x i else 0)
      (∑ j, b j) = 0 →
      ((∀ w, cost u ≤ cost w) ↔
       (∃ x : Fin m → ℤ, D x = b ∧
        cost u + (∑ i, ((x i)^2 - (if x i = 0 then 0 else 1))) = 0))) := by
  classical
  intro p n m L R b u cost D h
  constructor
  · intro best
    exact local_flow L R u b h fun S => best (u+inc S)
  · rintro ⟨x,bal,eq⟩ w
    have hw : 0 ≤ cost w + (∑ i, ((x i)^2 - (if x i = 0 then 0 else 1))) := by
      have e := lower L R x w
      change Dv L R x = b at bal
      rw [bal] at e
      exact e
    omega
