import Mathlib
open Finset
set_option maxHeartbeats 1800000 in
private theorem compress {U W : Type} [Fintype U] [Fintype W] [DecidableEq U]
    (v : U → W → ℚ) (b : W → ℚ) (M : ℚ)
    (h : ∃ x : U → ℚ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧
      ∀ i, (∑ j, x j * v j i) = b i) :
    ∃ x : U → ℚ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧
      (∀ i, (∑ j, x j * v j i) = b i) ∧ (univ.filter (fun j => x j ≠ 0)).card ≤ Fintype.card W := by
  classical
  let ok := fun x : U → ℚ => (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧ ∀ i, (∑ j, x j * v j i) = b i
  let supp := fun x : U → ℚ => univ.filter (fun j => x j ≠ 0)
  let sets := (univ : Finset U).powerset.filter fun S => ∃ x, ok x ∧ supp x = S
  have mem (x) (hx : ok x) : supp x ∈ sets := mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),x,hx,rfl⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨S,hS,best⟩ := sets.exists_min_image Finset.card ⟨_,mem y hy⟩
  obtain ⟨x,⟨nn,cm,eq⟩,es⟩ := (mem_filter.mp hS).2
  refine ⟨x,nn,cm,eq,?_⟩
  change (supp x).card ≤ _
  rw [es]
  have pos (j : ↥S) : 0 < x j.val := by
    have hj : j.val ∈ supp x := (show S ⊆ supp x from es.ge) j.property
    exact lt_of_le_of_ne (nn _) (Ne.symm (mem_filter.mp hj).2)
  by_contra! hc
  have dep : ¬ LinearIndependent ℚ (fun j : ↥S => v j.val) := by
    intro l
    have hh := l.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at hh
    omega
  obtain ⟨g,ge,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  have orient : ∃ d : ↥S → ℚ, (∑ i, d i • v i.val) = 0 ∧ 0 ≤ ∑ i, d i ∧ d j ≠ 0 := by
    rcases le_total 0 (∑ i, g i) with hl | hl
    · exact ⟨g,ge,hl,hj⟩
    refine ⟨fun i => -g i,?_,?_,neg_ne_zero.mpr hj⟩
    · simp only [neg_smul,sum_neg_distrib,ge,neg_zero]
    · rw [sum_neg_distrib]; exact neg_nonneg.mpr hl
  obtain ⟨d,de,ds,dj⟩ := orient
  have some : ∃ i, 0 < d i := by
    by_contra! no
    have h0 := sum_nonpos (s:=univ) fun i _ => no i
    exact dj ((sum_eq_zero_iff_of_nonpos (s:=univ) (fun i _ => no i)).mp
      (le_antisymm h0 ds) j (mem_univ _))
  obtain ⟨i,hi⟩ := some
  obtain ⟨t,ht,small⟩ := (univ.filter (fun i => 0 < d i)).exists_min_image
    (fun i => x i.val / d i) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := x t.val / d t
  have tp := (mem_filter.mp ht).2
  have ap : 0 < a := div_pos (pos t) tp
  let f := fun i => if h : i ∈ S then d ⟨i,h⟩ else 0
  have fe (i : ↥S) : f i.val = d i := by unfold f; rw [dif_pos i.property]
  have sumF (p : U → ℚ) : (∑ i, f i * p i) = ∑ i : ↥S, d i * p i.val := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [f,hi] : ∀ i ∈ univ, i ∉ S → f i * p i = 0),
      ← sum_coe_sort S]
    simp_rw [fe]
  let z := fun i => x i - a * f i
  have okz : ok z := by
    refine ⟨?_,?_,?_⟩
    · intro k
      apply sub_nonneg.mpr
      by_cases hk : k ∈ S
      · let q : ↥S := ⟨k,hk⟩
        change a * f q.val ≤ x q.val
        rw [fe]
        rcases lt_or_ge 0 (d q) with hq | hq
        · exact (le_div_iff₀ hq).mp (small q (mem_filter.mpr ⟨mem_univ _,hq⟩))
        exact (mul_nonpos_of_nonneg_of_nonpos ap.le hq).trans (nn _)
      simpa [f,hk] using nn k
    · have e := sumF (fun _ => 1)
      simp only [mul_one] at e
      unfold z
      rw [sum_sub_distrib,← mul_sum,e]
      exact (sub_le_self _ (mul_nonneg ap.le ds)).trans cm
    · intro k
      have u : (∑ i, d i * v i.val k) = 0 :=
        (Finset.sum_apply k univ (fun i : ↥S => d i • v i.val)).symm.trans (congrFun de k)
      simp only [z,sub_mul,mul_assoc,sum_sub_distrib,eq,← mul_sum,sumF,u,mul_zero,sub_zero]
  have sub : supp z ⊆ S := by
    intro k hk
    by_contra no
    have e : x k = 0 := by
      by_contra h
      exact no (es ▸ (show k ∈ supp x from mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (mem_filter.mp hk).2 (by simp [z,e,f,no])
  have e := eq_of_subset_of_card_le sub (best _ (mem z okz))
  have ht' : t.val ∈ supp z := e.symm ▸ t.property
  exact (mem_filter.mp ht').2 (by unfold z; rw [fe]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ tp.ne').symm)



set_option maxHeartbeats 1700000 in
theorem Conjectures.Goldbach.Hpw22aLayerRank : (by
  classical
  exact
    ∀ (E : Finset ℕ) (P : Finset (Finset ℕ)),
      (∀ A ∈ P, A ⊆ E ∧ A.Nonempty) →
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
      ∀ (I : Finset ℕ) (Y : ℕ → ℕ → ℤ) (w : ℕ → ℚ),
      (∀ j ∈ I, 0 ≤ w j) → (∑ j ∈ I, w j) = 1 →
      let x := fun i => ∑ j ∈ I, w j * (Y j i : ℚ)
      (∀ A ∈ P, ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ A, Y j i = ∑ i ∈ A, Y k i) →
      ∃ J ⊆ I, J.card + P.card ≤ E.card + 1 ∧
        ∃ v : ℕ → ℚ, (∀ j ∈ J, 0 < v j) ∧ (∑ j ∈ J, v j) = 1 ∧
          ∀ i ∈ E, ∑ j ∈ J, v j * (Y j i : ℚ) = x i) := by
  classical
  intro E P part apart I Y w nn tot x eq
  have rep (A : ↥P) : ∃ i, i ∈ A.val := (part A A.property).2
  choose a ha using rep
  have unique (A B : ↥P) (i : ℕ) (hi : i ∈ A.val) (hj : i ∈ B.val) : A = B := by
    by_contra no
    exact disjoint_left.mp (apart A A.property B B.property (fun e => no (Subtype.ext e))) hi hj
  let H := univ.image a
  have he : H ⊆ E := by
    intro i hi
    obtain ⟨A,_,rfl⟩ := mem_image.mp hi
    exact (part _ A.property).1 (ha A)
  have hp : H.card = P.card := by
    have inj : Function.Injective a := fun A B e => unique A B (a A) (ha A) (e.symm ▸ ha B)
    rw [show H = univ.image a from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let R := E \ H
  let Z : ↥I → Option ↥R → ℚ := fun j r => match r with
    | none => 1
    | some i => Y j i
  let b : Option ↥R → ℚ := fun r => match r with
    | none => 1
    | some i => x i
  have sol : ∃ y : ↥I → ℚ, (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ 1 ∧
      ∀ r, (∑ j, y j * Z j r) = b r := by
    refine ⟨fun j => w j,fun j => nn _ j.property,?_,?_⟩
    · rw [sum_coe_sort I w]; exact tot.le
    · rintro (_|i)
      · simpa only [Z,b,mul_one,sum_coe_sort] using (show (∑ j : ↥I, w j) = 1 by
          rw [sum_coe_sort I w,tot])
      · change (∑ j : ↥I, w j * (Y j i : ℚ)) = ∑ j ∈ I, w j * (Y j i : ℚ)
        exact sum_coe_sort I (fun j => w j * (Y j i : ℚ))
  obtain ⟨y,yy,_,link,bound⟩ := compress Z b 1 sol
  let T := univ.filter (fun j => y j ≠ 0)
  let J := T.image Subtype.val
  let v := fun j => if hj : j ∈ I then y ⟨j,hj⟩ else 0
  have ve (j : ↥I) : v j.val = y j := by unfold v; rw [dif_pos j.property]
  have hs : J ⊆ I := by
    intro j hj
    obtain ⟨q,_,rfl⟩ := mem_image.mp hj
    exact q.property
  have reduce (f : ℕ → ℚ) : (∑ j ∈ J, v j * f j) = ∑ j : ↥I, y j * f j := by
    unfold J
    rw [sum_image (fun i _ j _ e => Subtype.ext e)]
    simp_rw [ve]
    refine sum_subset (subset_univ _) ?_
    intro i _ h
    have e : y i = 0 := by by_contra n; exact h (mem_filter.mpr ⟨mem_univ _,n⟩)
    simp [e]
  have vt : (∑ j ∈ J, v j) = 1 := by
    have q := reduce (fun _ => 1)
    have r := link none
    simp only [Z,b,mul_one] at q r
    exact q.trans r
  have onR (i) (hi : i ∈ R) : (∑ j ∈ J, v j * (Y j i : ℚ)) = x i :=
    (reduce (fun j => (Y j i : ℚ))).trans (link (some ⟨i,hi⟩))
  refine ⟨J,hs,?_,v,?_,vt,?_⟩
  · have l : J.card ≤ T.card := card_image_le
    change T.card ≤ _ at bound
    rw [Fintype.card_option,Fintype.card_coe] at bound
    have eqr : R.card + H.card = E.card := card_sdiff_add_card_eq_card he
    omega
  · intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    rw [ve]
    exact lt_of_le_of_ne (yy q) (Ne.symm (mem_filter.mp hq).2)
  intro i hi
  by_cases rem : i ∈ H
  · obtain ⟨A,_,rfl⟩ := mem_image.mp rem
    obtain ⟨j₀,hj₀⟩ : I.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at tot
      exact zero_ne_one tot
    let c : ℚ := ∑ i ∈ A.val, (Y j₀ i : ℚ)
    have all (L : Finset ℕ) (hl : L ⊆ I) (g : ℕ → ℚ) (hg : ∑ j ∈ L, g j = 1) :
        (∑ i ∈ A.val, ∑ j ∈ L, g j * (Y j i : ℚ)) = c := by
      rw [sum_comm]
      calc
        _ = ∑ j ∈ L, g j * c := by
          refine sum_congr rfl fun j hj => ?_
          rw [← mul_sum]
          congr 1
          unfold c
          exact_mod_cast eq A A.property j (hl hj) j₀ hj₀
        _ = c := by rw [← sum_mul,hg,one_mul]
    have u := (all J hs v vt).trans (all I Subset.rfl w tot).symm
    have rest : (∑ i ∈ A.val.erase (a A), ∑ j ∈ J, v j * (Y j i : ℚ)) =
        ∑ i ∈ A.val.erase (a A), x i := by
      refine sum_congr rfl fun k hk => onR _ (mem_sdiff.mpr ?_)
      obtain ⟨n,kA⟩ := mem_erase.mp hk
      refine ⟨(part _ A.property).1 kA,?_⟩
      intro h
      obtain ⟨B,_,e⟩ := mem_image.mp h
      subst k
      exact n (congrArg a (unique B A _ (ha B) kA))
    change (∑ i ∈ A.val, ∑ j ∈ J, v j * (Y j i : ℚ)) = ∑ i ∈ A.val, x i at u
    rw [← add_sum_erase _ _ (ha A),← add_sum_erase _ x (ha A),rest] at u
    exact add_right_cancel u
  exact onR _ (mem_sdiff.mpr ⟨hi,rem⟩)
