import Mathlib
open Finset

/- The cut elimination lemma reproduces our accepted Hpt18aSiteCut proof.
   Below it we maximize the integral dual and compress the resulting prices. -/

namespace CutElimination
private def cap (i j : ℕ) (l u : ℤ) (A : Finset ℕ) :=
  (if i ∈ A ∧ j ∉ A then u else 0) - (if i ∉ A ∧ j ∈ A then l else 0)
private def flow (i j : ℕ) (z : ℤ) (A : Finset ℕ) :=
  (if i ∈ A then z else 0) - (if j ∈ A then z else 0)

private theorem crossing (i j : ℕ) {a b : ℤ} (h : a ≤ b) (A B : Finset ℕ) :
    cap i j a b (A ∪ B) + cap i j a b (A ∩ B) ≤ cap i j a b A + cap i j a b B := by
  by_cases ia : i ∈ A <;> by_cases ib : i ∈ B <;>
    by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
      simp [cap,ia,ib,ja,jb] <;> omega

private theorem flow_add (i j : ℕ) (z : ℤ) (A B : Finset ℕ) :
    flow i j z (A ∪ B) + flow i j z (A ∩ B) = flow i j z A + flow i j z B := by
  have each (k : ℕ) :
      (if k ∈ A ∪ B then z else 0) + (if k ∈ A ∩ B then z else 0) =
        (if k ∈ A then z else 0) + (if k ∈ B then z else 0) := by
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
  have := each i
  have := each j
  unfold flow
  omega

set_option maxHeartbeats 1600000 in
private theorem eliminate (V E : Finset ℕ) (s t : ℕ → ℕ) (l u : ℕ → ℤ)
    (data : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e)
    (D : Finset ℕ → ℤ) (zero : D ∅ = 0) (full : D V = 0)
    (modu : ∀ A B, D (A ∪ B) + D (A ∩ B) = D A + D B)
    (cuts : ∀ A ⊆ V, D A ≤ ∑ e ∈ E, cap (s e) (t e) (l e) (u e) A) :
    ∃ f : ℕ → ℤ, (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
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
set_option maxHeartbeats 1000000 in
private theorem siteCut : (by
  classical
  exact
    ∀ (V E : Finset ℕ) (s t : ℕ → ℕ) (l u b : ℕ → ℤ),
      (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e) →
      let ok := fun f : ℕ → ℤ =>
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
  have event (A : Finset ℕ) :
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

namespace SiteDual43

private def cutPoint (l u d : ℤ) := if d ≤ -1 then l else if 1 < d then u else max l (min 0 u)
private def gain (d z : ℤ) := |z| - d*z
private def value (l u d : ℤ) := gain d (cutPoint l u d)

private theorem bounds (l u d : ℤ) (h : l ≤ u) :
    l ≤ cutPoint l u d ∧ cutPoint l u d ≤ cutPoint l u (d+1) ∧ cutPoint l u (d+1) ≤ u := by
  unfold cutPoint
  split_ifs <;> omega

private theorem prefer (l u d x z : ℤ) (h : l ≤ u) (a : cutPoint l u d ≤ x)
    (b : x ≤ cutPoint l u (d+1)) (c : l ≤ z) (e : z ≤ u) :
    gain d x ≤ gain d z := by
  unfold gain
  unfold cutPoint at a b
  by_cases lo : d < -1
  · have hx : x = l := by split_ifs at a b <;> omega
    have h1 : |x| ≤ |z| + (z-x) := by rw [abs_eq_max_neg,abs_eq_max_neg]; omega
    nlinarith [mul_nonneg (show 0 ≤ -1-d by omega) (show 0 ≤ z-x by omega)]
  by_cases hi : 1 < d
  · have hx : x = u := by split_ifs at a b <;> omega
    have h1 : |x| ≤ |z| + (x-z) := by rw [abs_eq_max_neg,abs_eq_max_neg]; omega
    nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ x-z by omega)]
  have mid : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases mid with rfl|rfl|rfl <;> simp [abs_eq_max_neg] at a b ⊢ <;> omega

private theorem step (l u d : ℤ) (h : l ≤ u) :
    value l u (d+1) = value l u d - cutPoint l u (d+1) := by
  obtain ⟨a,b,c⟩ := bounds l u d h
  have eq := le_antisymm
    (prefer l u d _ _ h b le_rfl a (b.trans c))
    (prefer l u d _ _ h le_rfl b (a.trans b) c)
  unfold value
  rw [← eq]
  unfold gain
  ring

private theorem mv (l u d k : ℤ) (h : l ≤ u) 
    (hn : d < 0 → k < 0) (hp : 0 < d → 0 < k) (hz : d = 0 → k = 0)
    (hb : |k| ≤ |d|) :
    cutPoint l u k ≤ cutPoint l u d ∧ cutPoint l u (d+1) ≤ cutPoint l u (k+1) := by
  rw [abs_eq_max_neg,abs_eq_max_neg] at hb
  have dis : (d < 0 ∧ k < 0) ∨ (d = 0 ∧ k = 0) ∨ (0 < d ∧ 0 < k) := by
    rcases lt_trichotomy d 0 with a|a|a
    · exact .inl ⟨a,hn a⟩
    · exact .inr (.inl ⟨a,hz a⟩)
    · exact .inr (.inr ⟨a,hp a⟩)
  unfold cutPoint
  split_ifs <;> omega

private def compress (B : Finset ℤ) (x : ℤ) : ℤ := (B.filter fun k => k < x).card

private theorem squeeze (B : Finset ℤ) (x y : ℤ) (hx : x ∈ B) (h : x < y) :
    compress B x < compress B y ∧ compress B y - compress B x ≤ y - x := by
  let S := B.filter fun k => k < x
  let T := B.filter fun k => k < y
  have lt : S ⊂ T := by
    refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_trans (mem_filter.mp hi).2 h⟩,?_⟩
    intro bad
    exact lt_irrefl x (mem_filter.mp (bad (mem_filter.mpr ⟨hx,h⟩))).2
  have ss : T \ S ⊆ Ico x y := by
    intro i hi
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hi
    obtain ⟨hB,hy⟩ := mem_filter.mp ht
    exact mem_Ico.mpr ⟨le_of_not_gt fun hh => hs (mem_filter.mpr ⟨hB,hh⟩),hy⟩
  have bound := card_le_card ss
  rw [Int.card_Ico,card_sdiff_of_subset lt.1] at bound
  have := card_lt_card lt
  change (S.card:ℤ) < T.card ∧ (T.card:ℤ) - S.card ≤ y - x
  omega

private theorem shrink (l u x y : ℤ) (B : Finset ℤ) (hx : x ∈ B) (hy : y ∈ B) (h : l ≤ u) :
    let d := x - y
    let k := compress B x - compress B y
    cutPoint l u k ≤ cutPoint l u d ∧ cutPoint l u (d+1) ≤ cutPoint l u (k+1) := by
  apply mv _ _ _ _ h
  all_goals
    rcases lt_trichotomy x y with a|a|a
    · have := squeeze B x y hx a
      try simp only [abs_eq_max_neg]
      omega
    · subst y
      simp
    · have := squeeze B y x hy a
      try simp only [abs_eq_max_neg]
      omega

private theorem balance (V E : Finset ℕ) (s t : ℕ → ℕ) (b f p : ℕ → ℤ)
    (sv : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V)
    (h : ∀ i ∈ V, (∑ e ∈ E.filter (fun e => s e = i), f e) -
          (∑ e ∈ E.filter (fun e => t e = i), f e) = b i) :
    (∑ i ∈ V, p i*b i) = ∑ e ∈ E, (p (s e)-p (t e)) * f e := by
  calc
    _ = ∑ i ∈ V, p i * ((∑ e ∈ E.filter (fun e => s e = i), f e) -
          (∑ e ∈ E.filter (fun e => t e = i), f e)) := sum_congr rfl fun i hi => by rw [h i hi]
    _ = _ := by
      simp_rw [sum_filter,← sum_sub_distrib,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      simp_rw [mul_sub,mul_ite,mul_zero]
      rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (sv e he).1,ite_eq_left (sv e he).2,sub_mul]


private def diff (s t : ℕ → ℕ) (p : ℕ → ℤ) (e : ℕ) := p (s e) - p (t e)

private def score (V E : Finset ℕ) (s t : ℕ → ℕ) (l u b p : ℕ → ℤ) :=
  (∑ i ∈ V, p i * b i) + ∑ e ∈ E, value (l e) (u e) (diff s t p e)

private theorem raise (l u : ℤ) (h : l ≤ u) (x y : ℤ) (i j : ℕ) (A : Finset ℕ) :
    value l u ((x + if i ∈ A then 1 else 0) - (y + if j ∈ A then 1 else 0)) =
      value l u (x-y) - ((if i ∈ A ∧ j ∉ A then cutPoint l u (x-y+1) else 0) -
      (if i ∉ A ∧ j ∈ A then cutPoint l u (x-y) else 0)) := by
  have a := step l u (x-y) h
  have b := step l u (x-y-1) h
  rw [sub_add_cancel] at b
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj]
  · rw [show x + 1 - y = x-y+1 by ring]
    exact a
  · rw [show x - (y+1) = x-y-1 by ring]
    omega

set_option maxHeartbeats 1800000 in
private theorem critical (V E : Finset ℕ) (s t : ℕ → ℕ) (l u b p : ℕ → ℤ)
    (data : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e)
    (best : ∀ q, score V E s t l u b q ≤ score V E s t l u b p) (A : Finset ℕ) (ha : A ⊆ V) :
    (∑ i ∈ A, b i) ≤
          (∑ e ∈ E.filter (fun e => s e ∈ A ∧ t e ∉ A), cutPoint (l e) (u e) (diff s t p e+1)) -
          (∑ e ∈ E.filter (fun e => s e ∉ A ∧ t e ∈ A), cutPoint (l e) (u e) (diff s t p e)) := by
  let q := fun i => p i + if i ∈ A then 1 else 0
  have vertices : (∑ i ∈ V, q i * b i) = (∑ i ∈ V, p i*b i) + ∑ i ∈ A, b i := by
    unfold q
    simp_rw [add_mul,ite_mul,one_mul,zero_mul]
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]
  have edges : (∑ e ∈ E, value (l e) (u e) (diff s t q e)) =
      (∑ e ∈ E, value (l e) (u e) (diff s t p e)) -
        ((∑ e ∈ E.filter (fun e => s e ∈ A ∧ t e ∉ A), cutPoint (l e) (u e) (diff s t p e+1)) -
        (∑ e ∈ E.filter (fun e => s e ∉ A ∧ t e ∈ A), cutPoint (l e) (u e) (diff s t p e))) := by
    rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun e he => ?_
    exact raise _ _ (data e he).2.2 (p (s e)) (p (t e)) (s e) (t e) A
  have h := best q
  unfold score at h
  rw [vertices,edges] at h
  omega

end SiteDual43
open SiteDual43
set_option maxHeartbeats 2600000 in
theorem Conjectures.Goldbach.Hpt18aSitePrice : (by
  classical
  exact
    ∀ (V E : Finset ℕ) (s t : ℕ → ℕ) (l u b : ℕ → ℤ),
      (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e) →
      let ok := fun f : ℕ → ℤ =>
        (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
        ∀ i ∈ V, (∑ e ∈ E.filter (fun e => s e = i), f e) -
          (∑ e ∈ E.filter (fun e => t e = i), f e) = b i

      (∃ f, ok f) →
      let C := fun f : ℕ → ℤ => ∑ e ∈ E, |f e|
      ∃ (g p : ℕ → ℤ), ok g ∧ (∀ f, ok f → C g ≤ C f) ∧
        (∀ i ∈ V, 0 ≤ p i ∧ p i ≤ (V.card : ℤ)) ∧
        ∀ f, ok f → ((C f = C g) ↔
          (∀ e ∈ E, ∀ z : ℤ, l e ≤ z → z ≤ u e →
            |f e| - (p (s e) - p (t e)) * f e ≤ |z| - (p (s e) - p (t e)) * z))) := by
  classical
  intro V E s t l u b data ok feas C
  obtain ⟨w,hw⟩ := feas
  have sv : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V :=
    fun e he => ⟨(data e he).1,(data e he).2.1⟩
  have tot : (∑ i ∈ V, b i) = 0 := by
    simpa using balance V E s t b w (fun _ => 1) sv hw.2
  let F := score V E s t l u b
  have upper (p : ℕ → ℤ) : F p ≤ C w := by
    unfold F score C
    rw [balance V E s t b w p sv hw.2,← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    let d := diff s t p e
    have h := (data e he).2.2
    have bd := bounds (l e) (u e) d h
    have z := prefer (l e) (u e) d _ (w e) h le_rfl bd.2.1 (hw.1 e he).1 (hw.1 e he).2
    change d*w e + gain d (cutPoint (l e) (u e) d) ≤ |w e|
    unfold gain at *
    omega
  obtain ⟨_,⟨p,rfl⟩,opt⟩ := Int.exists_greatest_of_bdd (P := fun v => ∃ p, F p = v)
    ⟨C w,by rintro _ ⟨p,rfl⟩; exact upper p⟩ ⟨F 0,0,rfl⟩
  have best : ∀ q, F q ≤ F p := fun q => opt _ ⟨q,rfl⟩
  let L := fun e => cutPoint (l e) (u e) (diff s t p e)
  let R := fun e => cutPoint (l e) (u e) (diff s t p e + 1)
  have sides (e) (he : e ∈ E) : l e ≤ L e ∧ L e ≤ R e ∧ R e ≤ u e :=
    bounds _ _ _ (data e he).2.2
  have valid : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ L e ≤ R e :=
    fun e he => ⟨(sv e he).1,(sv e he).2,(sides e he).2.1⟩
  obtain ⟨g,hg,hbal⟩ := (siteCut V E s t L R b valid tot).mpr
    (critical V E s t l u b p data best)
  have good : ok g := by
    refine ⟨fun e he => ?_,hbal⟩
    exact ⟨(sides e he).1.trans (hg e he).1,(hg e he).2.trans (sides e he).2.2⟩
  let B := V.image p
  let r := fun i => compress B (p i)
  have bounded (i) (_ : i ∈ V) : 0 ≤ r i ∧ r i ≤ (V.card : ℤ) := by
    unfold r compress
    exact ⟨by omega,Int.ofNat_le.mpr ((card_filter_le _ _).trans card_image_le)⟩
  let G := fun e z => gain (diff s t r e) z
  have edge (e) (he : e ∈ E) (z : ℤ) (hl : l e ≤ z) (hu : z ≤ u e) : G e (g e) ≤ G e z := by
    obtain ⟨h1,h2,h3⟩ := data e he
    have a := shrink (l e) (u e) (p (s e)) (p (t e)) B
      (mem_image_of_mem p h1) (mem_image_of_mem p h2) h3
    exact prefer _ _ _ _ _ h3 (a.1.trans (hg e he).1) ((hg e he).2.trans a.2) hl hu
  have total (f) (hf : ok f) : (∑ e ∈ E, G e (f e)) = C f - ∑ i ∈ V, r i*b i := by
    unfold G gain diff C
    rw [sum_sub_distrib,balance V E s t b f r sv hf.2]
  have comp (f) (hf : ok f) (e) (he : e ∈ E) : G e (g e) ≤ G e (f e) :=
    edge e he _ (hf.1 e he).1 (hf.1 e he).2
  have minimal (f) (hf : ok f) : C g ≤ C f := by
    have a := sum_le_sum (comp f hf)
    rw [total g good,total f hf] at a
    omega
  refine ⟨g,r,good,minimal,bounded,?_⟩
  intro f hf
  constructor
  · intro eq e he z hl hu
    have low := single_le_sum (s := E) (f := fun j => G j (f j)-G j (g j))
      (fun j hj => sub_nonneg.mpr (comp f hf j hj)) he
    rw [sum_sub_distrib,total f hf,total g good,eq] at low
    exact (show G e (f e) ≤ G e (g e) by omega).trans (edge e he z hl hu)
  · intro allE
    have le : (∑ e ∈ E, G e (f e)) ≤ ∑ e ∈ E, G e (g e) :=
      sum_le_sum fun e he => allE e he (g e) (good.1 e he).1 (good.1 e he).2
    rw [total f hf,total g good] at le
    exact le_antisymm (by omega) (minimal f hf)
