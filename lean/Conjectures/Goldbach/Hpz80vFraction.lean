import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 900000 in

theorem Conjectures.Goldbach.Hpz80vFraction : (by
  classical
  exact
    ∀ (d n q : ℕ) (b : Fin d → ℕ) (x : Fin d → ℕ → ℕ),
      0 < d → 0 < q → (∀ j, ∀ i < n, x j i ≤ q) →
      (∀ j, (∑ i ∈ Finset.range n, x j i) ≤ q*b j) →
      ∀ (G : Finset ℕ) (w : ℕ → ℕ) (l r : ℕ → Fin d → ℕ),
        (∀ g ∈ G, ∀ j, l g j ≤ r g j ∧ r g j ≤ n) →
        ∃ C : Fin d → Finset ℕ, (∀ j, C j ⊆ Finset.range n ∧ (C j).card ≤ b j) ∧
          (d^d - (d-1)^d) * (∑ g ∈ G, w g * min q
            (∑ j, ∑ i ∈ Finset.Ico (l g j) (r g j), x j i)) ≤
          d^d * q * ∑ g ∈ G.filter (fun g => ∃ j, ¬ Disjoint (C j) (Finset.Ico (l g j) (r g j))), w g) := by
  classical
  have miss :
    ∀ (d n q : ℕ) (b : Fin d → ℕ) (x : Fin d → ℕ → ℕ),
      0 < d → 0 < q → (∀ j, ∀ i < n, x j i ≤ q) →
      (∀ j, (∑ i ∈ Finset.range n, x j i) ≤ q*b j) →
      ∃ C : Fin d → Fin q → Finset ℕ,
        (∀ j a, C j a ⊆ Finset.range n ∧ (C j a).card ≤ b j) ∧
        ∀ l r : Fin d → ℕ, (∀ j, l j ≤ r j ∧ r j ≤ n) →
          (Finset.univ.filter fun f : Fin d → Fin q =>
            ∀ j, Disjoint (C j (f j)) (Finset.Ico (l j) (r j))).card =
          ∏ j, (q - ∑ i ∈ Finset.Ico (l j) (r j), x j i) := by
    have offset :
      ∀ (n b q : ℕ) (x : ℕ → ℕ), 0 < q → (∀ i < n, x i ≤ q) →
        (∑ i ∈ Finset.range n, x i) ≤ q*b →
        ∃ C : Fin q → Finset ℕ, (∀ a, C a ⊆ Finset.range n ∧ (C a).card ≤ b) ∧
          ∀ l r : ℕ, l ≤ r → r ≤ n →
          (Finset.univ.filter fun a : Fin q => ¬ Disjoint (C a) (Finset.Ico l r)).card =
            min q (∑ i ∈ Finset.Ico l r, x i) := by
      intro n b q x pos _ tot
      let s := fun i => ∑ j ∈ Finset.range i, x j
      have step (i) : s (i+1) = s i + x i := Finset.sum_range_succ _ _
      have mono : Monotone s := monotone_nat_of_le_succ fun i => by rw [step];omega
      let f := fun t : ℕ => (⟨t % q,Nat.mod_lt _ pos⟩ : Fin q)
      let C := fun a => (Finset.range n).filter fun i => ∃ t, s i ≤ t ∧ t < s (i+1) ∧ f t = a
      refine ⟨C,?_,?_⟩
      · intro a
        refine ⟨Finset.filter_subset _ _,?_⟩
        have h (i : ↥(C a)) : ∃ t, s i.val ≤ t ∧ t < s (i.val+1) ∧ f t = a :=
          (Finset.mem_filter.mp i.property).2
        choose t ht using h
        let g := fun i : ↥(C a) => t i / q
        have lt (i) : g i < b := by
          have u : i.val < n := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
          apply (Nat.div_lt_iff_lt_mul pos).mpr
          rw [mul_comm]
          exact ((ht i).2.1.trans_le (mono u)).trans_le tot
        have inj : Function.Injective g := by
          intro i j e
          have m : t i % q = t j % q := congrArg Fin.val ((ht i).2.2.trans (ht j).2.2.symm)
          have eq : t i = t j := by
            change t i / q = t j / q at e
            have h := Nat.mod_add_div (t i) q
            rwa [m,e,Nat.mod_add_div,eq_comm] at h
          have l := (ht i).1
          have r := (ht j).1
          have u := (ht i).2.1
          have v := (ht j).2.1
          apply Subtype.ext
          rcases lt_trichotomy i.val j.val with c|c|c
          · have := mono (show i.val+1 ≤ j.val from c)
            omega
          · exact c
          have := mono (show j.val+1 ≤ i.val from c)
          omega
        simpa using Fintype.card_le_of_injective (fun i : ↥(C a) => (⟨g i,lt i⟩ : Fin b))
          (fun _ _ e => inj (congrArg Fin.val e))
      intro l r le rn
      have eq : (Finset.univ.filter fun a : Fin q => ¬ Disjoint (C a) (Finset.Ico l r)) =
          (Finset.Ico (s l) (s r)).image f := by
        ext a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_disjoint_iff,Finset.mem_image]
        constructor
        · rintro ⟨i,h,c⟩
          obtain ⟨p,u⟩ := Finset.mem_Ico.mp c
          obtain ⟨t,d,e,z⟩ := (Finset.mem_filter.mp h).2
          exact ⟨t,Finset.mem_Ico.mpr ⟨(mono p).trans d,e.trans_le (mono u)⟩,z⟩
        rintro ⟨t,h,e⟩
        obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp h
        let A := (Finset.Ico l r).filter fun i => s i ≤ t
        have ll : l < r := lt_of_not_ge fun z => (not_le.mpr a2) ((mono z).trans a1)
        have ne : A.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,ll⟩,a1⟩⟩
        let i := A.max' ne
        obtain ⟨w,b1⟩ := Finset.mem_filter.mp (show i ∈ A from A.max'_mem ne)
        obtain ⟨p,u⟩ := Finset.mem_Ico.mp w
        have d : t < s (i+1) := by
          by_contra! z
          have q : i+1 < r := by
            have m : i+1 ≠ r := fun e => by rw [e] at z;omega
            omega
          have k : i+1 ≤ i := Finset.le_max' A _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega,q⟩,z⟩)
          omega
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (u.trans_le rn),t,b1,d,e⟩,w⟩
      have sm : s l + (∑ i ∈ Finset.Ico l r, x i) = s r := Finset.sum_range_add_sum_Ico x le
      rw [eq,show (∑ i ∈ Finset.Ico l r, x i) = s r-s l by omega]
      change _ = min q (s r-s l)
      let k := min q (s r-s l)
      apply le_antisymm
      · exact le_min (by simpa using Finset.card_le_univ ((Finset.Ico (s l) (s r)).image f))
          (Finset.card_image_le.trans (by simp))
      have inj : Set.InjOn f (↑(Finset.Ico (s l) (s l+k)) : Set ℕ) := by
        intro i hi j hj e
        obtain ⟨a,c⟩ := Finset.mem_Ico.mp hi
        obtain ⟨b,d⟩ := Finset.mem_Ico.mp hj
        have h : k ≤ q := min_le_left _ _
        have m : i % q = j % q := congrArg Fin.val e
        have u := Nat.mod_add_div i q
        have v := Nat.mod_add_div j q
        rcases lt_trichotomy (i/q) (j/q) with z|z|z
        · have p := Nat.mul_le_mul_left q (show i/q+1 ≤ j/q from z)
          rw [Nat.mul_succ] at p
          omega
        · rw [z] at u;omega
        have p := Nat.mul_le_mul_left q (show j/q+1 ≤ i/q from z)
        rw [Nat.mul_succ] at p
        omega
      have sub : Finset.Ico (s l) (s l+k) ⊆ Finset.Ico (s l) (s r) := by
        have u := mono le
        have v : k ≤ s r-s l := min_le_right _ _
        intro i hi
        obtain ⟨p,t⟩ := Finset.mem_Ico.mp hi
        exact Finset.mem_Ico.mpr ⟨p,by omega⟩
      have h := Finset.card_le_card (Finset.image_subset_image (f := f) sub)
      rw [Finset.card_image_of_injOn inj] at h
      simpa [k] using h
    intro d n q b x _ hq hx h
    choose C hc hC using fun j => offset n (b j) q (x j) hq (hx j) (h j)
    refine ⟨C,hc,?_⟩
    intro l r a
    let A := fun j => Finset.univ.filter fun y => Disjoint (C j y) (Finset.Ico (l j) (r j))
    have z : (Finset.univ.filter fun f : Fin d → Fin q =>
        ∀ j, Disjoint (C j (f j)) (Finset.Ico (l j) (r j))) = Fintype.piFinset A := by
      ext f
      simp [A]
    rw [z,Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro j _
    have e := hC j _ _ (a j).1 (a j).2
    have l : (A j)ᶜ = Finset.univ.filter fun y =>
        ¬ Disjoint (C j y) (Finset.Ico (l j) (r j)) := by ext;simp [A]
    have t := Finset.card_add_card_compl (A j)
    rw [l,e,Fintype.card_fin] at t
    omega
  intro d n q b x hd hq hx h G w l r hr
  obtain ⟨C,good,count⟩ := miss d n q b x hd hq hx h
  let V := Fin d → Fin q
  let ok := fun (f : V) (g : ℕ) => ∃ j, ¬ Disjoint (C j (f j)) (Finset.Ico (l g j) (r g j))
  let W := fun f => ∑ g ∈ G.filter (ok f), w g
  have total : Fintype.card V = q^d := by simp [V]
  let : Nonempty V := ⟨fun _ => ⟨0,hq⟩⟩
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  refine ⟨fun j => C j (f j),fun j => good j _,?_⟩
  let s := fun g j => ∑ i ∈ Finset.Ico (l g j) (r g j), x j i
  let H := fun g => (Finset.univ.filter fun a => ok a g).card
  have prob (g) (hg : g ∈ G) :
      q^d*((d^d-(d-1)^d)*min q (∑ j,s g j)) ≤ d^d*q*H g := by
    let t := min q (∑ j,s g j)
    let z := fun j => q - s g j
    have eq : H g + ∏ j,z j = q^d := by
      let A := Finset.univ.filter fun a => ok a g
      have e : Aᶜ = Finset.univ.filter fun a : V =>
          ∀ j, Disjoint (C j (a j)) (Finset.Ico (l g j) (r g j)) := by
        ext a
        simp [A,ok]
      have c := Finset.card_add_card_compl A
      rw [e,count _ _ (hr g hg),total] at c
      exact c
    have sum : (∑ j,z j)+t ≤ d*q := by
      by_cases u : ∀ j, s g j ≤ q
      · have e : (∑ j,z j)+(∑ j,s g j) = d*q := by
          rw [← Finset.sum_add_distrib]
          simp [z,fun j => Nat.sub_add_cancel (u j)]
        unfold t
        omega
      push Not at u
      obtain ⟨j,h⟩ := u
      have e : (∑ i,z i)+q ≤ ∑ _ : Fin d,q := by
        have r : (∑ i : Fin d,if i=j then q else 0) = q := by simp
        calc
          _ = (∑ i,z i)+(∑ i : Fin d,if i=j then q else 0) := by rw [r]
          _ ≤ _ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro i _
            unfold z
            split
            · subst i;omega
            omega
      simpa using (Nat.add_le_add_left (show t ≤ q from min_le_left _ _) _).trans e
    have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    have qp : 0 < (q:ℝ) := by exact_mod_cast hq
    have tp : (t:ℝ) ≤ q := by exact_mod_cast (show t ≤ q from min_le_left _ _)
    have dm : (0:ℝ) ≤ d-1 := sub_nonneg.mpr (by exact_mod_cast hd)
    have am : (d:ℝ)^d * (∏ j,(z j:ℝ)) ≤ ((d:ℝ)*q-t)^d := by
      have a := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) (fun j => (z j:ℝ))
        (fun _ _ => zero_le_one) (by simpa using dp) (fun _ _ => by positivity)
      simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,one_mul] at a
      have e : (∑ j,(z j:ℝ)) + (t:ℝ) ≤ (d:ℝ)*q := by exact_mod_cast sum
      have b := (le_div_iff₀ dp).mp a
      have c : (d:ℝ)*(∏ j,(z j:ℝ))^((d:ℝ)⁻¹) ≤ (d:ℝ)*q-t := by linarith
      have p := pow_le_pow_left₀ (by positivity) c d
      rwa [mul_pow,Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at p
    have cv := (convexOn_pow (𝕜 := ℝ) d).2
      (show (d:ℝ)*q ∈ Set.Ici 0 from (mul_pos dp qp).le)
      (show ((d:ℝ)-1)*q ∈ Set.Ici 0 from mul_nonneg dm qp.le)
      (show 0 ≤ ((q:ℝ)-t)/q from div_nonneg (sub_nonneg.mpr tp) qp.le)
      (show 0 ≤ (t:ℝ)/q by positivity) (by field_simp;ring)
    simp only [smul_eq_mul] at cv
    rw [show ((q:ℝ)-t)/q*(d*q)+(t:ℝ)/q*((d-1:ℝ)*q) = d*q-t by field_simp;ring,
        mul_pow (d:ℝ),mul_pow ((d:ℝ)-1)] at cv
    have c := am.trans cv
    field_simp at c
    have e : (H g:ℝ) + (∏ j,(z j:ℝ)) = (q:ℝ)^d := by exact_mod_cast eq
    have ld : (d-1)^d ≤ d^d := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    change q^d*((d^d-(d-1)^d)*t) ≤ _
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast [Nat.cast_sub ld,Nat.cast_sub hd]
    rw [show (H g:ℝ) = (q:ℝ)^d - (∏ j,(z j:ℝ)) by linarith]
    linarith only [c]
  have avg : (∑ g ∈ G,w g * H g) ≤ q^d*W f := by
    calc
      _ = ∑ a : V,W a := by
        simp only [W,Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ _ : V,W f := Finset.sum_le_sum mx
      _ = _ := by simp [total]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hq d)
  calc
    _ ≤ d^d*q*(∑ g ∈ G,w g*H g) := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      have e := Nat.mul_le_mul_left (w g) (prob g hg)
      unfold s at e
      exact (by convert e using 1 <;> ring)
    _ ≤ d^d*q*(q^d*W f) := Nat.mul_le_mul_left _ avg
    _ = q^d*(d^d*q*W f) := by ring
