import Mathlib
private lemma findD (l n : ℕ) (hl : 2 ≤ l) (hn : l ≤ n) :
    ∃ d, l ≤ d ∧ d ≤ n ∧ ¬ Nat.Coprime n d ∧
      (∀ j, l ≤ j → j < d → Nat.Coprime n j) ∧
      (l=2 → d = n.minFac ∧ (d=n ↔ Nat.Prime n)) := by
  have bad (m : ℕ) (hm : 2 ≤ m) (h : m ∣ n) : ¬ Nat.Coprime n m := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_right h]
    omega
  have ex : ∃ d, l ≤ d ∧ ¬ Nat.Coprime n d := ⟨n,hn,bad n (by omega) (dvd_refl _)⟩
  let d := Nat.find ex
  obtain ⟨a,b⟩ := Nat.find_spec ex
  have u : d ≤ n := Nat.find_min' ex ⟨hn,bad n (by omega) (dvd_refl _)⟩
  refine ⟨d,a,u,b,fun j hj e => Classical.byContradiction fun f => Nat.find_min ex e ⟨hj,f⟩,?_⟩
  intro h
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have hi : d ≤ n.minFac := Nat.find_min' ex ⟨by omega,bad _ h2 (Nat.minFac_dvd n)⟩
  have lo : n.minFac ≤ d := by
    by_contra! e
    exact b (Nat.coprime_of_lt_minFac (by omega) e)
  have he := le_antisymm hi lo
  exact ⟨he,by rw [he,Nat.prime_def_minFac,and_iff_right (show 2 ≤ n by omega)]⟩
lemma timing (n j : ℕ) (hj : 2 ≤ j) :
    let hole := fun t : ℕ => (j-2+t*n) % j
                                       ∃ t : ℕ, 0 < t ∧ t ≤ j ∧ (∀ i < t, hole i + 1 < j ∧ (0 < i → hole i + 2 < j)) ∧ (if Nat.Coprime n j then hole t+1=j ∧ (t*n) % j=1 ∧ t < j else hole t+2=j ∧ t=j/Nat.gcd n j) := by
  classical
  intro hole
  have jp : 0 < j := by omega
  let g := Nat.gcd n j
  have dg : g ∣ j := Nat.gcd_dvd_right n j
  have dn : g ∣ n := Nat.gcd_dvd_left n j
  have gp : 0 < g := Nat.pos_of_dvd_of_pos dg jp
  have period (i : ℕ) : i*n % j = 0 ↔ j/g ∣ i := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    have e : j ∣ i*n ↔ j/g ∣ i*(n/g) := by
      rw [← Nat.mul_dvd_mul_iff_left (b:=j/g) gp,Nat.mul_div_cancel' dg,
        ← Nat.mul_assoc,Nat.mul_comm g i,Nat.mul_assoc,Nat.mul_div_cancel' dn]
    rw [e]
    exact ⟨(Nat.coprime_div_gcd_div_gcd (m:=n) (n:=j) gp).symm.dvd_of_dvd_mul_right,
      fun h => dvd_mul_of_dvd_left h _⟩
  have shape (i : ℕ) : hole i = if i*n % j < 2 then j-2+i*n % j else i*n % j-2 := by
    change (j-2+i*n) % j = _
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show j-2<j by omega)]
    have := Nat.mod_lt (i*n) jp
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have pre (t : ℕ) (le : t ≤ j/g) (no : ∀ i < t, i*n % j ≠ 1) :
      ∀ i < t, hole i + 1 < j ∧ (0 < i → hole i + 2 < j) := by
    intro i hi
    have ni := no i hi
    have hr := Nat.mod_lt (i*n) jp
    have z : 0 < i → i*n % j ≠ 0 := fun a b =>
      (not_le_of_gt (hi.trans_le le)) (Nat.le_of_dvd a ((period i).mp b))
    rw [shape]
    split <;> omega
  by_cases cop : Nat.Coprime n j
  · letI : NeZero j := ⟨jp.ne'⟩
    letI : Fact (1 < j) := ⟨by omega⟩
    let u := ZMod.unitOfCoprime n cop
    let a := (↑(u⁻¹) : ZMod j)
    have ex : ∃ t : ℕ, t*n % j = 1 := by
      refine ⟨a.val,?_⟩
      rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
      have e : a * (n:ZMod j) = 1 := Units.inv_mul u
      rw [e,ZMod.val_one]
    let t := Nat.find ex
    have et : t*n % j = 1 := Nat.find_spec ex
    have tt : t < j := by
      have b : a.val*n % j = 1 := by
        rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
        have e : a * (n:ZMod j) = 1 := Units.inv_mul u
        rw [e,ZMod.val_one]
      exact lt_of_le_of_lt (Nat.find_min' ex b) (ZMod.val_lt a)
    have tp : 0 < t := by
      by_contra! hh
      rw [show t = 0 by omega] at et
      simp at et
    have eg : g = 1 := cop
    refine ⟨t,tp,tt.le,pre t (by rw [eg,Nat.div_one];exact tt.le) (fun _ h => Nat.find_min ex h),?_⟩
    rw [ite_eq_left cop]
    exact ⟨by rw [shape,et];simp;omega,et,tt⟩
  · have tp : 0 < j/g := Nat.div_pos (Nat.le_of_dvd jp dg) gp
    have no (i : ℕ) (_ : i < j/g) : i*n % j ≠ 1 := by
      intro eq
      have h : g ∣ i*n % j := (Nat.dvd_mod_iff dg).mpr (dvd_mul_of_dvd_right dn i)
      rw [eq] at h
      exact cop (Nat.eq_one_of_dvd_one h)
    refine ⟨j/g,tp,Nat.div_le_self _ _,pre _ le_rfl no,?_⟩
    rw [ite_eq_right cop]
    exact ⟨by rw [shape,(period _).mpr (dvd_refl _)];simp;omega,rfl⟩
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.TmCoprimePassClock : (by
  classical
  exact
    ∀ (A : Type) (R : A → A → ℕ → Prop) (E : ℕ → ℕ → A) (X : ℕ → A)
      (cost : ℕ → ℕ → ℕ) (n l : ℕ), 2 ≤ l → l ≤ n →
    (∀ z, R z z 0) →
    (∀ z y v i k, R z y i → R y v k → R z v (i+k)) →
    let hole := fun j t : ℕ => (j-2+t*n) % j
    let dest := fun j x : ℕ =>
      if x+1=j then E (j+1) x else if x+2=j then X j else E j x
    let total := fun j h : ℕ =>
      let x := (h+n) % j
      cost j h + (if x+1=j then 3 else if x+2=j then 1 else 4)
    let spent := fun j m : ℕ => ∑ i ∈ Finset.range m, total j (hole j i)
    (∀ j h, l ≤ j → j < n → h+1 < j →
      R (E j h) (dest j ((h+n) % j)) (total j h)) →
    ∃ (d : ℕ) (t : ℕ → ℕ),
      let prior := fun j => ∑ a ∈ Finset.Ico l j, spent a (t a)
      l ≤ d ∧ d ≤ n ∧ ¬ Nat.Coprime n d ∧
      (∀ j, l ≤ j → j < d → Nat.Coprime n j) ∧
      (l=2 → d = n.minFac ∧ (d=n ↔ Nat.Prime n)) ∧
      (∀ j, l ≤ j → j ≤ d → j < n →
        0 < t j ∧ t j ≤ j ∧
        (∀ i < t j, hole j i + 1 < j ∧
          (0 < i → hole j i + 2 < j) ∧
          R (E l (l-2)) (E j (hole j i)) (prior j + spent j i)) ∧
        (if j < d then hole j (t j)+1=j ∧ (t j*n) % j=1 ∧ t j < j
          else hole j (t j)+2=j ∧ t j=j/Nat.gcd n j)) ∧
      R (E l (l-2)) (if d=n then E n (n-2) else X d)
        (prior d + if d=n then 0 else spent d (t d))) := by
  classical
  intro A R E X cost n l hl hn refl tr hole dest total spent step
  obtain ⟨d,ld,dn,nd,before,fac⟩ := findD l n hl hn
  have th (j : ℕ) (hj : 2 ≤ j) : ∃ t : ℕ, 0 < t ∧ t ≤ j ∧
      (∀ i < t, hole j i + 1 < j ∧ (0 < i → hole j i + 2 < j)) ∧
      (if Nat.Coprime n j then hole j t+1=j ∧ (t*n) % j=1 ∧ t < j
       else hole j t+2=j ∧ t=j/Nat.gcd n j) := timing n j hj
  choose! t ht using th
  refine ⟨d,t,?_⟩
  intro prior
  have hz (j : ℕ) (hj : l ≤ j) : hole j 0 = j-2 := by
    simp only [hole,zero_mul,add_zero,Nat.mod_eq_of_lt (show j-2 < j by omega)]
  have hs (j i : ℕ) : hole j (i+1) = (hole j i+n) % j := by
    simp only [hole,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]
  let start := E l (l-2)
  have run (j : ℕ) (hj : l ≤ j) (jn : j < n)
      (st : R start (E j (j-2)) (prior j)) (i : ℕ) (hi : i < t j) :
      R start (E j (hole j i)) (prior j + spent j i) ∧
      R start (dest j (hole j (i+1))) (prior j + spent j (i+1)) := by
    induction i with
    | zero =>
      have r : R start (E j (hole j 0)) (prior j + spent j 0) := by simpa [spent,hz j hj] using st
      refine ⟨r,?_⟩
      rw [hs,show spent j (0+1) = spent j 0 + total j (hole j 0) from Finset.sum_range_succ _ _,← add_assoc]
      exact tr _ _ _ _ _ r (step j _ hj jn ((ht j (by omega)).2.2.1 0 hi).1)
    | succ i ih =>
      have r := (ih (by omega)).2
      have u := (ht j (by omega)).2.2.1 (i+1) hi
      have v := u.2 (by omega)
      rw [show dest j (hole j (i+1)) = E j (hole j (i+1)) by
        unfold dest;rw [if_neg (by omega),if_neg (by omega)]] at r
      refine ⟨r,?_⟩
      rw [hs j (i+1),show spent j (i+1+1) = spent j (i+1) + total j (hole j (i+1)) from
        Finset.sum_range_succ _ _,← add_assoc]
      exact tr _ _ _ _ _ r (step j _ hj jn u.1)
  have finish (j : ℕ) (hj : l ≤ j) (jn : j < n)
      (st : R start (E j (j-2)) (prior j)) :
      R start (dest j (hole j (t j))) (prior j + spent j (t j)) := by
    have pos := (ht j (by omega)).1
    simpa only [Nat.sub_add_cancel pos] using (run j hj jn st (t j-1) (by omega)).2
  have init (j : ℕ) (hj : l ≤ j) (jd : j ≤ d) : R start (E j (j-2)) (prior j) := by
    induction j, hj using Nat.le_induction with
    | base => simpa [prior,start] using refl (E l (l-2))
    | succ j hj ih =>
      have r := finish j hj (by omega) (ih (by omega))
      have u := (ht j (by omega)).2.2.2
      rw [if_pos (before j hj (by omega))] at u
      have e := u.1
      rw [show dest j (hole j (t j)) = E (j+1) (j+1-2) by
        unfold dest;rw [if_pos e];congr 1;omega] at r
      unfold prior at *
      rw [Finset.sum_Ico_succ_top hj]
      exact r
  refine ⟨ld,dn,nd,before,fac,?_,?_⟩
  · intro j hj jd jn
    obtain ⟨pos,le,s,e⟩ := ht j (by omega)
    refine ⟨pos,le,fun i hi => ⟨(s i hi).1,(s i hi).2,(run j hj jn (init j hj jd) i hi).1⟩,?_⟩
    by_cases u : j < d
    · rw [if_pos (before j hj u)] at e;rw [if_pos u];exact e 
    · have : j = d := by omega
      subst j
      simpa [nd] using e
  · by_cases u : d = n
    · subst d
      simpa using init n ld le_rfl
    have r := finish d ld (by omega) (init d ld le_rfl)
    have e := (ht d (by omega)).2.2.2
    rw [if_neg nd] at e
    have k := e.1
    rw [if_neg u,if_neg u]
    rwa [show dest d (hole d (t d)) = X d by unfold dest;rw [if_neg (by omega),if_pos k]] at r
