import Mathlib

open Finset

private theorem slide {ι : Type} : (by
  classical
  exact
    ∀ (J : Finset ι) (e u v : ι → ℝ) (a b A B : ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ A → 0 ≤ B →
      (∑ j ∈ J, (u j - v j)^2) ≤ A+B →
      let F := fun t : ℝ => (∑ j ∈ J, (e j + t*(u j - v j))^2) +
        A*(a+t)*(1-(a+t)) + B*(b-t)*(1-(b-t))
      ∃ t : ℝ, 0 ≤ a+t ∧ a+t ≤ 1 ∧ 0 ≤ b-t ∧ b-t ≤ 1 ∧
        (a+t = 0 ∨ a+t = 1 ∨ b-t = 0 ∨ b-t = 1) ∧ F t ≤ F 0) := by
  classical
  intro J e u v a b A B ha ha' hb hb' _ _ hd F
  let L := 2 * (∑ j ∈ J, e j * (u j - v j)) + A*(1-2*a) - B*(1-2*b)
  have drop (t : ℝ) (h : t*L ≤ 0) : F t ≤ F 0 := by
    have eq : F t = F 0 + t*L + t^2 * ((∑ j ∈ J, (u j - v j)^2) - (A+B)) := by
      have aux (j : ι) : (e j + t*(u j-v j))^2 = e j^2 +
          2*t*(e j * (u j-v j)) + t^2*(u j-v j)^2 := by ring
      unfold F L
      simp only [aux,sum_add_distrib,← mul_sum,zero_mul,add_zero]
      ring
    rw [eq]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hd))).trans
      (add_le_of_nonpos_right h)
  rcases le_total L 0 with hl|hl
  · rcases le_total (1-a) b with h|h
    · exact ⟨1-a,by linarith,by linarith,by linarith,by linarith,
        Or.inr (Or.inl (by ring)),drop _ (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl)⟩
    exact ⟨b,by linarith,by linarith,by linarith,by linarith,
      Or.inr (Or.inr (Or.inl (sub_self b))),drop _ (mul_nonpos_of_nonneg_of_nonpos hb hl)⟩
  rcases le_total (-a) (b-1) with h|h
  · exact ⟨b-1,by linarith,by linarith,by linarith,by linarith,
      Or.inr (Or.inr (Or.inr (by ring))),drop _ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl)⟩
  exact ⟨-a,by linarith,by linarith,by linarith,by linarith,
    Or.inl (by ring),drop _ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl)⟩

private theorem roundQuota {ι : Type} (I : Finset ℕ) (J : Finset ι)
    (g k : ℕ → ℕ) (x c : ℕ → ℝ) (f : ℕ → ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ c i)
    (hq : ∀ t ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = t), x i) = k t)
    (hd : ∀ i ∈ I, ∀ h ∈ I, g i = g h → (∑ j ∈ J, (f i j - f h j)^2) ≤ c i + c h) :
    ∃ S ⊆ I, (∀ t ∈ I.image g, (S.filter (fun i => g i = t)).card = k t) ∧
      (∑ j ∈ J, ((∑ i ∈ S, f i j) - ∑ i ∈ I, x i * f i j)^2) ≤ ∑ i ∈ I, c i * x i * (1 - x i) := by
  classical
  let frag (y : ℕ → ℝ) := I.filter (fun i => 0 < y i ∧ y i < 1)
  let err (y : ℕ → ℝ) (j : ι) := (∑ i ∈ I, y i * f i j) - ∑ i ∈ I, x i * f i j
  let pen (y : ℕ → ℝ) (i : ℕ) := c i * y i * (1-y i)
  let cost (y : ℕ → ℝ) := (∑ j ∈ J, (err y j)^2) + ∑ i ∈ I, pen y i
  let OK (y : ℕ → ℝ) := (∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∀ t ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = t), y i) = k t) ∧ cost y ≤ cost x
  have ex : ∃ n : ℕ, ∃ y, OK y ∧ (frag y).card = n :=
    ⟨_,x,⟨fun i hi => ⟨(hx i hi).1,(hx i hi).2.1⟩,hq,le_rfl⟩,rfl⟩
  obtain ⟨y,⟨hy,hg,he⟩,hm⟩ := Nat.find_spec ex
  have intVal (i : ℕ) (hi : i ∈ I) (h : i ∉ frag y) : y i = 0 ∨ y i = 1 := by
    obtain ⟨h1,h2⟩ := hy i hi
    by_contra! hh
    exact h (mem_filter.mpr ⟨hi,lt_of_le_of_ne h1 (Ne.symm hh.1),lt_of_le_of_ne h2 hh.2⟩)
  have done : frag y = ∅ := by
    by_contra hn
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨haI,ha0,ha1⟩ := mem_filter.mp ha
    have other : ∃ b ∈ frag y, b ≠ a ∧ g b = g a := by
      by_contra! unique
      let T := I.filter fun i => g i = g a
      have haT : a ∈ T := mem_filter.mpr ⟨haI,rfl⟩
      let M := ((T.erase a).filter fun i => y i = 1).card
      have eq : (∑ i ∈ T.erase a, y i) = (M:ℝ) := by
        unfold M
        rw [← sum_boole]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hne,ht⟩ := mem_erase.mp hi
        obtain ⟨hiI,hiG⟩ := mem_filter.mp ht
        rcases intVal i hiI (fun h => unique i h hne hiG) with h|h <;> simp [h]
      have ht : (∑ i ∈ T, y i) = (k (g a):ℝ) := hg _ (mem_image_of_mem _ haI)
      rw [← add_sum_erase T y haT,eq] at ht
      have h1 : M < k (g a) := by exact_mod_cast (show (M:ℝ) < k (g a) by linarith)
      have h2 : k (g a) < M+1 := by exact_mod_cast (show (k (g a):ℝ) < M+1 by linarith)
      omega
    obtain ⟨b,hb,hne,hba⟩ := other
    obtain ⟨hbI,hb0,hb1⟩ := mem_filter.mp hb
    obtain ⟨t,ht0,ht1,hu0,hu1,hend,hcost⟩ :=
      slide J (err y) (f a) (f b) (y a) (y b) (c a) (c b)
        ha0.le ha1.le hb0.le hb1.le (hx a haI).2.2 (hx b hbI).2.2 (hd a haI b hbI hba.symm)
    let z (i : ℕ) := y i + (if i=a then t else 0) - (if i=b then t else 0)
    have za : z a = y a+t := by simp [z,Ne.symm hne]
    have zb : z b = y b-t := by simp [z,hne]
    have zu (i : ℕ) (na : i ≠ a) (nb : i ≠ b) : z i = y i := by simp [z,na,nb]
    have hz : OK z := by
      refine ⟨?_,?_,le_trans ?_ he⟩
      · intro i hi
        by_cases h : i=a
        · rw [h,za];exact ⟨ht0,ht1⟩
        by_cases h' : i=b
        · rw [h',zb];exact ⟨hu0,hu1⟩
        rw [zu i h h']
        exact hy i hi
      · intro s hs
        rw [← hg s hs]
        simp only [z,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_filter,haI,hbI,hba]
        ring
      have step (j : ι) : err z j = err y j + t*(f a j-f b j) := by
        simp only [err,z,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,
          sum_add_distrib,sum_ite_eq',ite_eq_left haI,ite_eq_left hbI]
        ring
      have shift : (∑ i ∈ I, pen z i) = (∑ i ∈ I, pen y i) +
          (pen z a - pen y a) + (pen z b - pen y b) := by
        have heq (i : ℕ) : pen z i = pen y i +
            (if i=a then pen z a - pen y a else 0) + (if i=b then pen z b - pen y b else 0) := by
          by_cases h : i=a
          · subst i;simp [Ne.symm hne]
          by_cases h' : i=b
          · subst i;simp [hne]
          simp [pen,h,h',zu i h h']
        rw [sum_congr rfl (fun i _ => heq i)]
        simp only [sum_add_distrib,sum_ite_eq',ite_eq_left haI,ite_eq_left hbI]
      unfold cost
      rw [shift]
      simp only [step]
      simp only [zero_mul,add_zero,sub_zero] at hcost
      simp only [pen,za,zb]
      linarith only [hcost]
    have sub : frag z ⊆ frag y := by
      intro i hi
      by_cases h : i=a
      · exact h.symm ▸ ha
      by_cases h' : i=b
      · exact h'.symm ▸ hb
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, by rw [← zu i h h'];exact (mem_filter.mp hi).2⟩
    have lt : frag z ⊂ frag y := by
      refine ⟨sub,fun hs => ?_⟩
      have aa := (mem_filter.mp (hs ha)).2
      have bb := (mem_filter.mp (hs hb)).2
      rw [za] at aa
      rw [zb] at bb
      rcases hend with h|h|h|h <;> linarith
    exact (Nat.find_min ex ((card_lt_card lt).trans_eq hm)) ⟨z,hz,rfl⟩
  let S := I.filter fun i => y i = 1
  have val (i : ℕ) (hi : i ∈ I) : y i = if y i = 1 then 1 else 0 := by
    rcases intVal i hi (by simp [done]) with h|h <;> simp [h]
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro t ht
    have eq := hg t ht
    rw [sum_congr rfl (fun i hi => val i (mem_filter.mp hi).1),sum_boole] at eq
    have h : (I.filter fun i => g i = t).filter (fun i => y i = 1) =
        S.filter (fun i => g i = t) := by ext i;simp [S,and_comm,and_assoc]
    rw [h] at eq
    exact_mod_cast eq
  have eq (j : ι) : (∑ i ∈ S, f i j) = ∑ i ∈ I, y i * f i j := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rcases intVal i hi (by simp [done]) with h|h <;> simp [h]
  have cost0 : cost x = ∑ i ∈ I, pen x i := by simp [cost,err]
  have nn : 0 ≤ ∑ i ∈ I, pen y i :=
    sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hx i hi).2.2 (hy i hi).1)
      (sub_nonneg.mpr (hy i hi).2)
  simp only [eq]
  exact le_trans (le_add_of_nonneg_right nn) (he.trans_eq cost0)

theorem Conjectures.Goldbach.Hpz51aJoint : (by
  classical
  exact
    ∀ (I J D : Finset ℕ) (g k : ℕ → ℕ) (x : ℕ → ℝ) (r u : ℕ → ℕ → ℝ),
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 ∧ ∀ j ∈ J, 0 ≤ r i j) →
      (∀ t ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = t), x i) = k t) →
      let E := fun (S : Finset ℕ) (f : ℕ → ℝ) => ((∑ i ∈ S, f i) - ∑ i ∈ I, x i * f i)^2
      ∃ S ⊆ I, (∀ t ∈ I.image g, (S.filter (fun i => g i = t)).card = k t) ∧
        (∑ j ∈ J, E S (fun i => r i j)) +
          (∑ j ∈ D, ∑ h ∈ D, E S (fun i => u i j * u i h)) ≤
        ∑ i ∈ I, x i * (1 - x i) * ((∑ j ∈ J, r i j ^ 2) + (∑ j ∈ D, u i j ^ 2)^2)) := by
  classical
  intro I J D g k x r u hx hq E
  let M := J.disjSum (D ×ˢ D)
  let F (i : ℕ) := Sum.elim (r i) (fun p : ℕ × ℕ => u i p.1 * u i p.2)
  let c (i : ℕ) := (∑ j ∈ J, r i j ^ 2) + (∑ j ∈ D, u i j ^ 2)^2
  have diag (i : ℕ) : (∑ j ∈ M, F i j ^ 2) = c i := by
    unfold M c
    rw [sum_disjSum,sum_product,show (∑ j ∈ D, u i j ^ 2)^2 = _ from sq _, sum_mul_sum]
    simp only [F,Sum.elim_inl,Sum.elim_inr,mul_pow]
  have nn (i : ℕ) : 0 ≤ c i := by
    unfold c
    exact add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have pos (i : ℕ) (hi : i ∈ I) (h : ℕ) (hh : h ∈ I) :
      0 ≤ ∑ j ∈ M, F i j * F h j := by
    unfold M
    rw [sum_disjSum,sum_product]
    apply add_nonneg
    · exact sum_nonneg fun j hj => mul_nonneg ((hx i hi).2.2 j hj) ((hx h hh).2.2 j hj)
    have he : 0 ≤ (∑ j ∈ D, u i j * u h j)^2 := sq_nonneg _
    rw [sq,sum_mul_sum] at he
    apply he.trans
    refine sum_le_sum fun j _ => sum_le_sum fun t _ => ?_
    simp only [F,Sum.elim_inr]
    exact le_of_eq (by ring)
  have bound (i : ℕ) (hi : i ∈ I) (h : ℕ) (hh : h ∈ I) (_ : g i = g h) :
      (∑ j ∈ M, (F i j - F h j)^2) ≤ c i + c h := by
    have eq (j) : (F i j - F h j)^2 = F i j^2 + F h j^2 - 2 * (F i j * F h j) := by ring
    simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,diag]
    exact sub_le_self _ (mul_nonneg (by norm_num) (pos i hi h hh))
  obtain ⟨S,hs,hk,hv⟩ := roundQuota I M g k x c F
    (fun i hi => ⟨(hx i hi).1,(hx i hi).2.1,nn i⟩) hq bound
  refine ⟨S,hs,hk,?_⟩
  unfold M at hv
  rw [sum_disjSum,sum_product] at hv
  apply hv.trans
  exact sum_le_sum fun i _ => le_of_eq (by unfold c;ring)
