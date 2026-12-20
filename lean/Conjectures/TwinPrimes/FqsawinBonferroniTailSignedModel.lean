import Mathlib
open Finset Polynomial
namespace TwinSignedTail
noncomputable section
open scoped Classical

variable {I Ω : Type} [Fintype Ω]
def cnt (b : I → Ω → Prop) (B S : Finset I) :=
  ∑ x : Ω, if (∀ i ∈ B, b i x) ∧ (∀ i ∈ S, ¬ b i x) then (1:ℝ) else 0

lemma sieve (b : I → Ω → Prop) (p : I → ℝ) (A : Finset I) (m : ℕ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1)
    (hex : ∀ B ⊆ A, B.card ≤ m →
      cnt b B ∅ = Fintype.card Ω * ∏ i ∈ B, p i)
    (S : Finset I) (hS : S ⊆ A) (B : Finset I) (hB : B ⊆ A)
    (hd : Disjoint S B) (d : ℕ) (hm : B.card + d ≤ m) :
    |cnt b B S - (Fintype.card Ω * ∏ i ∈ B, p i) * ∏ i ∈ S, (1-p i)| ≤
      (Fintype.card Ω * ∏ i ∈ B, p i) * (∏ i ∈ S, (1+4*p i)) / (4:ℝ)^d := by
  induction S using Finset.induction_on generalizing B d with
  | empty =>
    rw [hex B hB (by omega), prod_empty, prod_empty, mul_one, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) (prod_nonneg fun i hi => (hp i (hB hi)).1)) (by positivity)
  | @insert i S hi ih =>
    obtain ⟨hiA,hSA⟩ := Finset.insert_subset_iff.mp hS
    obtain ⟨hiB,hdS⟩ := Finset.disjoint_insert_left.mp hd
    have hBp : 0 ≤ (Fintype.card Ω : ℝ) * ∏ j ∈ B, p j :=
      mul_nonneg (by positivity) (prod_nonneg fun j hj => (hp j (hB hj)).1)
    cases d with
    | zero =>
      rw [pow_zero, div_one]
      have h1 : 0 ≤ cnt b B (insert i S) := sum_nonneg fun x _ => by split <;> norm_num
      have h2 : cnt b B (insert i S) ≤ (Fintype.card Ω : ℝ) * ∏ j ∈ B, p j := by
        rw [← hex B hB (by omega)]
        apply sum_le_sum
        intro x _
        simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
        split_ifs <;> simp_all only [le_refl,zero_le_one]; tauto
      have h3 : ∀ j ∈ insert i S, 0 ≤ 1-p j ∧ 1-p j ≤ 1 ∧ 1 ≤ 1+4*p j := by
        intro j hj
        obtain ⟨u,v⟩ := hp j (hS hj)
        exact ⟨by linarith, by linarith, by linarith⟩
      have h4 : (1:ℝ) ≤ ∏ j ∈ insert i S, (1+4*p j) :=
        one_le_prod₀ fun j hj => (h3 j hj).2.2
      have h5 : ∏ j ∈ insert i S, (1-p j) ≤ (1:ℝ) :=
        prod_le_one₀ (fun j hj => (h3 j hj).1) fun j hj => (h3 j hj).2.1
      have h6 := prod_nonneg (s := insert i S) (f := fun j => 1-p j) fun j hj => (h3 j hj).1
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hBp h6,mul_le_mul_of_nonneg_left h4 hBp,
        mul_le_mul_of_nonneg_left h5 hBp]
    | succ d =>
      have h1 := ih hSA B hB hdS (d+1) hm
      have h2 := ih hSA (insert i B) (insert_subset_iff.mpr ⟨hiA,hB⟩)
        (disjoint_insert_right.mpr ⟨hi,hdS⟩) d (by rw [card_insert_of_notMem hiB]; omega)
      have recu : cnt b B (insert i S) = cnt b B S - cnt b (insert i B) S := by
        unfold cnt
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        simp only [Finset.forall_mem_insert]
        by_cases hb : b i x <;> simp [hb]
      rw [prod_insert hiB] at h2
      rw [recu, prod_insert hi, prod_insert hi]
      rw [abs_le] at h1 h2 ⊢
      rw [pow_succ] at h1 ⊢
      simp only [div_eq_mul_inv,mul_inv] at h1 h2 ⊢
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

variable {F : Type} [Field F]
abbrev Pr (F : Type) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}
lemma cop {i j : Pr F} (h : i ≠ j) : IsCoprime i.val j.val := by
  rw [i.property.2.coprime_iff_not_dvd]
  exact fun hd => h (Subtype.ext (eq_of_monic_of_associated i.property.1 j.property.1
    (i.property.2.associated_of_dvd j.property.2 hd)))

def modVec (B : Finset (Pr F)) (f : F[X]) := fun i : B => AdjoinRoot.mk i.val.val f

lemma onto {B : Finset (Pr F)} {n : ℕ} (h : ∑ i ∈ B, i.val.natDegree ≤ n)
    (v : ∀ i : B, AdjoinRoot i.val.val) :
    ∃ f : degreeLT F n, modVec B f.val = v := by
  let J : B → Ideal F[X] := fun i => Ideal.span {i.val.val}
  have hj : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop (fun he => hij (Subtype.ext he)))
  obtain ⟨r,hr⟩ := Ideal.pi_quotient_surjective hj v
  let D := ∏ i ∈ B, i.val
  have hD : D.Monic := monic_prod_of_monic B _ fun i _ => i.property.1
  have hd : D.natDegree ≤ n := by
    unfold D
    rwa [natDegree_prod_of_monic B _ fun i _ => i.property.1]
  have hl : r %ₘ D ∈ degreeLT F n := by
    apply mem_degreeLT.mpr
    refine (degree_modByMonic_lt r hD).trans_le ?_
    rw [degree_eq_natDegree hD.ne_zero]
    exact_mod_cast hd
  refine ⟨⟨_,hl⟩,?_⟩
  funext i
  have hz : AdjoinRoot.mk i.val.val D = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (dvd_prod_of_mem (fun i : Pr F => i.val) i.property)
  have he := congrArg (AdjoinRoot.mk i.val.val) (modByMonic_add_div r D)
  rw [map_add,map_mul,hz,zero_mul,add_zero] at he
  exact he.trans (hr i)

lemma uniform {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (g : G → H) (h : ∀ y, ∃ t, ∀ x, g (x+t) = g x + y) (w : H → ℝ) :
    ∑ x, w (g x) = (Fintype.card G : ℝ) * (∑ y, w y) / Fintype.card H := by
  rw [eq_div_iff (by positivity), mul_comm]
  calc
    _ = ∑ y : H, ∑ x : G, w (g x + y) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro y _
      obtain ⟨t,ht⟩ := h y
      simp_rw [← ht]
      exact (Equiv.sum_comp (Equiv.addRight t) (fun x => w (g x))).symm
    _ = _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.addLeft (g x)) w

lemma bad_sum {G : Type} [AddCommGroup G] [Fintype G] (a : G) :
    (∑ x : G, if x = 0 ∨ x+a = 0 then (1:ℝ) else 0) = if a = 0 then 1 else 2 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [ite_eq_right ha]
  have hh (x : G) : (if x = 0 ∨ x+a = 0 then (1:ℝ) else 0) =
      (if x = 0 then 1 else 0) + (if x = -a then 1 else 0) := by
    rw [← eq_neg_iff_add_eq_zero]
    by_cases hx : x = 0 <;> simp [hx,ha]
  simp_rw [hh]
  rw [sum_add_distrib]
  norm_num

variable {F : Type} [Field F] [Fintype F]
def pol {n : ℕ} (f : Fin n → F) := X ^ n + ((degreeLTEquiv F n).symm f).val
def bad (n : ℕ) (h : F[X]) (i : Pr F) (f : Fin n → F) :=
  i.val ∣ pol f ∨ i.val ∣ pol f + h
def wt (h : F[X]) (i : Pr F) : ℝ := if i.val ∣ h then 1 else 2
def prob (h : F[X]) (i : Pr F) := wt h i / (Fintype.card F : ℝ) ^ i.val.natDegree

lemma counts (h : F[X]) {n : ℕ} {B : Finset (Pr F)}
    (hd : ∑ i ∈ B, i.val.natDegree ≤ n) :
    cnt (bad n h) B ∅ = (Fintype.card (Fin n → F) : ℝ) * ∏ i ∈ B, prob h i := by
  let R : B → Type := fun i => AdjoinRoot i.val.val
  let : ∀ i : B, Fintype (R i) := fun i =>
    Fintype.ofEquiv (Fin i.val.val.natDegree → F)
      (AdjoinRoot.powerBasisAux' i.val.property.1).equivFun.symm.toEquiv
  have card (i : B) : Fintype.card (R i) = Fintype.card F ^ i.val.val.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' i.val.property.1).equivFun.toEquiv]
    simp
  let g := fun f : Fin n → F => modVec B (pol f)
  let W := fun (i : B) (a : R i) =>
    if a = 0 ∨ a + AdjoinRoot.mk i.val.val h = 0 then (1:ℝ) else 0
  let w := fun v : ∀ i : B, R i => ∏ i, W i (v i)
  have trans : ∀ v : ∀ i : B, R i, ∃ t, ∀ x, g (x+t) = g x + v := by
    intro v
    obtain ⟨f,hf⟩ := onto hd v
    refine ⟨degreeLTEquiv F n f,fun x => ?_⟩
    rw [← hf]
    funext i
    simp [g,pol,modVec,map_add,add_assoc]
  have hw : ∑ v, w v = ∏ i ∈ B, wt h i := by
    unfold w
    rw [← Fintype.prod_sum W, ← B.prod_attach (wt h)]
    apply prod_congr rfl
    intro i _
    unfold W wt
    rw [bad_sum, AdjoinRoot.mk_eq_zero]
  have hc : (Fintype.card (∀ i : B, R i) : ℝ) =
      ∏ i ∈ B, (Fintype.card F : ℝ) ^ i.val.natDegree := by
    rw [Fintype.card_pi, Nat.cast_prod, ← B.prod_attach
      (fun i => (Fintype.card F : ℝ) ^ i.val.natDegree)]
    apply prod_congr rfl
    intro i _
    rw [card, Nat.cast_pow]
  have he : cnt (bad n h) B ∅ = ∑ f, w (g f) := by
    apply sum_congr rfl
    intro f _
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
    have ht (i : B) : W i (g f i) = if bad n h i.val f then 1 else 0 := by
      unfold W g modVec bad
      rw [← map_add]
      have hh : (AdjoinRoot.mk i.val.val (pol f) = 0 ∨ AdjoinRoot.mk i.val.val (pol f+h) = 0) ↔
          (i.val.val ∣ pol f ∨ i.val.val ∣ pol f + h) := or_congr AdjoinRoot.mk_eq_zero AdjoinRoot.mk_eq_zero
      split_ifs <;> tauto
    unfold w
    by_cases hb : ∀ i ∈ B, bad n h i f
    · rw [ite_eq_left hb]
      exact (prod_eq_one fun i _ => by rw [ht,ite_eq_left (hb i i.property)]).symm
    · rw [ite_eq_right hb]
      push Not at hb
      obtain ⟨i,hi,hi'⟩ := hb
      exact (prod_eq_zero (mem_univ (⟨i,hi⟩ : B)) (by rw [ht,ite_eq_right hi'])).symm
  rw [he,uniform g trans w,hw,hc]
  unfold prob
  rw [prod_div_distrib,mul_div_assoc]
lemma small (y : ℕ) : ∃ A : Finset (Pr F), ∀ i, i ∈ A ↔ i.val.natDegree ≤ y := by
  let T := {i : Pr F | i.val.natDegree ≤ y}
  let g : T → (Fin (y+1) → F) := fun i => degreeLTEquiv F _ ⟨i.val.val,
    mem_degreeLT.mpr (by rw [degree_eq_natDegree i.val.property.1.ne_zero]; exact_mod_cast Nat.lt_succ_of_le i.property)⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : degreeLT F (y+1) => a.val) ((degreeLTEquiv F _).injective h)))
  have hf := Set.finite_coe_iff.mp (Finite.of_injective g hg)
  exact ⟨hf.toFinset,fun i => hf.mem_toFinset⟩

lemma mass (h : F[X]) (y : ℕ) (A : Finset (Pr F))
    (ha : ∀ i ∈ A, i.val.natDegree ≤ y) :
    ∑ i ∈ A, prob h i ≤ 2 * ∑ d ∈ Icc 1 y, (1:ℝ) / d := by
  let deg := fun i : Pr F => i.val.natDegree
  have hf : ∀ i ∈ A, deg i ∈ Icc 1 y := fun i hi =>
    mem_Icc.mpr ⟨i.property.2.natDegree_pos,ha i hi⟩
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  refine sum_le_sum ?_
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  let B := A.filter fun i => deg i = d
  have hb (i) (hi : i ∈ B) : i.val.natDegree = d := (mem_filter.mp hi).2
  let D : F[X] := X ^ Fintype.card F ^ d - X
  have ht : 1 < Fintype.card F ^ d := Nat.one_lt_pow hd'.ne' Fintype.one_lt_card
  have hv : (∏ i ∈ B, i.val) ∣ D := by
    apply prod_dvd_of_coprime
    · exact fun _ _ _ _ hij => cop hij
    intro i hi
    unfold D
    rw [← Nat.card_eq_fintype_card, ← i.property.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    rw [hb i hi]
  have hn := natDegree_le_of_dvd hv (X_pow_sub_X_ne_zero ht)
  rw [natDegree_prod_of_monic B _ fun i _ => i.property.1,
      sum_congr (s₂ := B) rfl hb, sum_const, smul_eq_mul, natDegree_X_pow_sub_X ht] at hn
  have hc : (B.card : ℝ) * d ≤ (Fintype.card F : ℝ) ^ d := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i ∈ B, 2 / (Fintype.card F : ℝ)^d := by
      apply sum_le_sum
      intro i hi
      unfold prob wt
      rw [hb i hi]
      exact div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
        (by positivity) (by positivity)]
      linarith


lemma numerical {I : Type} (A : Finset I) (p : I → ℝ) (k : ℕ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 2/3)
    (hk : Real.exp 1 * (∑ i ∈ A, p i) ≤ k) :
    (∏ i ∈ A, (1+4*p i)) / (4:ℝ)^(4*k) ≤
      (∏ i ∈ A, (1-p i)) * (2:ℝ)^(1-2*(k:ℤ)) := by
  have ht (i) (hi : i ∈ A) : 1 + 4*p i ≤ (1-p i)*Real.exp (7*p i) := by
    obtain ⟨h1,h2⟩ := hp i hi
    have hv : 1 ≤ (1-p i)*Real.exp (3*p i) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
      nlinarith
    rw [show 7*p i = 3*p i+4*p i by ring,Real.exp_add,← mul_assoc]
    exact le_trans (by linarith [Real.add_one_le_exp (4*p i)] : 1+4*p i ≤ Real.exp (4*p i))
      (le_mul_of_one_le_left (Real.exp_pos _).le hv)
  have he : 7*(∑ i ∈ A, p i) ≤ (k:ℝ) * 3 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le
      (show 0 ≤ ∑ i ∈ A, p i from sum_nonneg fun i hi => (hp i hi).1)]
  have hb : Real.exp (7*(∑ i ∈ A, p i)) ≤ (64:ℝ)^k := by
    refine (Real.exp_le_exp.mpr he).trans ?_
    rw [Real.exp_nat_mul,show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (le_trans
      (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _) (by norm_num)) _
  have hM : 0 ≤ ∏ i ∈ A, (1-p i) := prod_nonneg fun i hi => by linarith [(hp i hi).2]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∏ i ∈ A, ((1-p i)*Real.exp (7*p i)) :=
      prod_le_prod₀ (fun i hi => by linarith [(hp i hi).1]) ht
    _ = (∏ i ∈ A, (1-p i)) * Real.exp (7*(∑ i ∈ A, p i)) := by
      rw [prod_mul_distrib,mul_sum,Real.exp_sum]
    _ ≤ (∏ i ∈ A, (1-p i)) * (64:ℝ)^k := mul_le_mul_of_nonneg_left hb hM
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,← Nat.cast_ofNat (R := ℤ) (n := 2),
        ← Nat.cast_mul,zpow_natCast,pow_mul,pow_mul]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_pow]
      norm_num

end
end TwinSignedTail

open TwinSignedTail Finset Polynomial in
theorem Conjectures.TwinPrimes.FqsawinBonferroniTailSignedModel : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      3 ≤ Fintype.card F →
      let q : ℝ := (Fintype.card F : ℝ)
      ∀ (n y k : ℕ) (h : Polynomial F), h ≠ 0 → h.natDegree < n →
      1 ≤ y → 1 ≤ k → 4 * k * y ≤ n →
      (Real.exp 1 * (2 * ∑ d ∈ Finset.Icc 1 y, (1 : ℝ) / (d : ℝ)) ≤ (k : ℝ)) →
      let mkM : (Fin n → F) → Polynomial F := fun f =>
        Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
      let model : ℝ := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
        if π.val.natDegree ≤ y then
          (1 - (if π.val ∣ h then (1 : ℝ) else 2) / q ^ π.val.natDegree)
        else 1
      let exactAvoid : ℕ := ((Finset.univ : Finset (Fin n → F)).filter
        (fun f => ∀ π : Polynomial F, π.Monic → Irreducible π → π.natDegree ≤ y →
          ¬ (π ∣ mkM f) ∧ ¬ (π ∣ (mkM f + h)))).card
      |(exactAvoid : ℝ) / q ^ n - model| ≤
        model * ((2 : ℝ) ^ (1 - 2 * (k : ℤ)))) := by
  classical
  intro F _ _ hF q n y k h _ _ _ _ hn hk mkM model exactAvoid
  obtain ⟨A,hA⟩ := small (F := F) y
  have hp (i : Pr F) (_hi : i ∈ A) : 0 ≤ prob h i ∧ prob h i ≤ 2/3 := by
    have hq : (3:ℝ) ≤ (Fintype.card F : ℝ)^i.val.natDegree := by
      exact_mod_cast hF.trans (Nat.le_self_pow i.property.2.natDegree_pos.ne' _)
    unfold prob wt
    constructor
    · split <;> positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      split <;> linarith
  have hcnt : ∀ B ⊆ A, B.card ≤ 4*k →
      cnt (bad n h) B ∅ = (Fintype.card (Fin n → F):ℝ) * ∏ i ∈ B, prob h i := by
    intro B hB hb
    apply counts
    calc
      _ ≤ ∑ _i ∈ B, y := sum_le_sum fun i hi => (hA i).mp (hB hi)
      _ = B.card * y := by rw [sum_const,smul_eq_mul]
      _ ≤ n := (Nat.mul_le_mul_right y hb).trans hn
  have hest := sieve (bad n h) (prob h) A (4*k)
    (fun i hi => ⟨(hp i hi).1, by linarith [(hp i hi).2]⟩)
    hcnt A (Subset.refl _) ∅ (empty_subset _) (disjoint_empty_right A) (4*k) (by simp)
  have hnum := numerical A (prob h) k hp
    ((mul_le_mul_of_nonneg_left (mass h y A fun i hi => (hA i).mp hi) (Real.exp_pos _).le).trans hk)
  have hm : model = ∏ i ∈ A, (1-prob h i) := by
    unfold model
    rw [tprod_eq_prod (s := A) (fun i hi => by rw [ite_eq_right (mt (hA i).mpr hi)])]
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_left ((hA i).mp hi)]
    rfl
  have hpol (f : Fin n → F) : mkM f = pol f := by
    unfold mkM pol
    simp only [C_mul_X_pow_eq_monomial]
    rfl
  have he : (exactAvoid:ℝ) = cnt (bad n h) ∅ A := by
    unfold exactAvoid cnt
    rw [← sum_boole]
    apply sum_congr rfl
    intro f _
    have heq : (∀ π : F[X], π.Monic → Irreducible π → π.natDegree ≤ y →
          ¬ (π ∣ mkM f) ∧ ¬ (π ∣ (mkM f + h))) ↔ (∀ i ∈ A, ¬ bad n h i f) := by
      rw [hpol]
      constructor
      · intro hh i hi
        exact not_or.mpr (hh i.val i.property.1 i.property.2 ((hA i).mp hi))
      · intro hh π hm' hi hd
        let i : Pr F := ⟨π,hm',hi⟩
        exact not_or.mp (hh i ((hA i).mpr hd))
    simp only [Finset.notMem_empty,false_implies,implies_true,true_and,heq]
  have hc : (Fintype.card (Fin n → F) : ℝ) = q ^ n := by simp [q]
  have hq : 0 < q ^ n := by unfold q; positivity
  rw [prod_empty,mul_one,hc] at hest
  rw [hm,he]
  refine le_trans ?_ hnum
  rw [div_sub' hq.ne', abs_div,abs_of_pos hq, div_le_iff₀ hq]
  rw [mul_comm _ (q^n),← mul_div_assoc]
  exact hest
