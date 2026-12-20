import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Hpk18mPascalSumsAux

private def M {p : ℕ} (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) : ZMod p :=
  ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)

private lemma sum_comm_zmod {α β : Type*} {p : ℕ} (s : Finset α) (t : Finset β)
    (f : α → β → ZMod p) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private lemma zmod_mul_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {a b : ZMod p}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val * b.val : ℕ) : ZMod p) = 0 := by
    simpa [Nat.cast_mul, ha, hb] using h
  have hdvd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ p).mp hab
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · left; rw [← ha]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h1
  · right; rw [← hb]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h2

private lemma zmod_mul_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases zmod_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma zmod_mul_inv_cancel {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval_lt : a.val < p := ZMod.val_lt a
  have hval_ne : a.val ≠ 0 := by
    intro h0
    apply ha
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
  have hndvd : ¬ p ∣ a.val := by
    intro hdvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hdvd
    omega
  have hcop : Nat.Coprime a.val p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]

private lemma lucas_step {p : ℕ} [Fact (Nat.Prime p)] (a b : ℕ) :
    (Nat.choose a b : ZMod p) =
      (Nat.choose (a % p) (b % p) : ZMod p) * (Nat.choose (a / p) (b / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
  have hz : (Nat.choose a b : ZMod p) =
      ((Nat.choose (a % p) (b % p) * Nat.choose (a / p) (b / p) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  simpa [Nat.cast_mul] using hz

private lemma lucas_pow {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ (k r b d c : ℕ), b < p ^ k → c < p ^ k →
      (Nat.choose (r * p ^ k + b) (d * p ^ k + c) : ZMod p) =
        (Nat.choose r d : ZMod p) * (Nat.choose b c : ZMod p) := by
  intro k
  induction k with
  | zero =>
    intro r b d c hb hc
    have hb0 : b = 0 := by simpa using hb
    have hc0 : c = 0 := by simpa using hc
    subst hb0; subst hc0
    simp
  | succ k ih =>
    intro r b d c hb hc
    have hp : 0 < p := (Fact.out : Nat.Prime p).pos
    have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hA_mod : (r * p ^ (k + 1) + b) % p = b % p := by
      have : r * p ^ (k + 1) + b = (r * p ^ k) * p + b := by rw [hpow]; ring
      rw [this, Nat.mul_add_mod_self_right]
    have hB_mod : (d * p ^ (k + 1) + c) % p = c % p := by
      have : d * p ^ (k + 1) + c = (d * p ^ k) * p + c := by rw [hpow]; ring
      rw [this, Nat.mul_add_mod_self_right]
    have hA_div : (r * p ^ (k + 1) + b) / p = r * p ^ k + b / p := by
      have : r * p ^ (k + 1) + b = b + p * (r * p ^ k) := by rw [hpow]; ring
      rw [this, Nat.add_mul_div_left _ _ hp, add_comm]
    have hB_div : (d * p ^ (k + 1) + c) / p = d * p ^ k + c / p := by
      have : d * p ^ (k + 1) + c = c + p * (d * p ^ k) := by rw [hpow]; ring
      rw [this, Nat.add_mul_div_left _ _ hp, add_comm]
    have hb_div : b / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [hpow] using hb
    have hc_div : c / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [hpow] using hc
    rw [lucas_step (r * p ^ (k + 1) + b) (d * p ^ (k + 1) + c),
      hA_mod, hB_mod, hA_div, hB_div, ih r (b / p) d (c / p) hb_div hc_div]
    rw [lucas_step b c]
    ring

private lemma lucas_mod_pow {p k n m : ℕ} [Fact (Nat.Prime p)] (hm : m < p ^ k) :
    (Nat.choose (n % p ^ k) m : ZMod p) = (Nat.choose n m : ZMod p) := by
  have hq : 0 < p ^ k := pow_pos (Fact.out : Nat.Prime p).pos k
  have hdiv : n = (n / p ^ k) * p ^ k + n % p ^ k := by
    rw [mul_comm]; exact (Nat.div_add_mod n (p ^ k)).symm
  have h0 : m = 0 * p ^ k + m := by simp
  conv_rhs => rw [hdiv, h0]
  rw [lucas_pow k (n / p ^ k) (n % p ^ k) 0 m (Nat.mod_lt n hq) hm]
  simp

private lemma choose_moments_zero_implies_zero {p : ℕ} (m : ℕ) (h : ℕ → ZMod p)
    (hM : ∀ i < m, ∑ b ∈ Finset.range m, h b * (Nat.choose b i : ZMod p) = 0) :
    ∀ b < m, h b = 0 := by
  have hdown : ∀ t ≤ m, ∀ b < m, m - t ≤ b → h b = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ b hb hle
      omega
    | succ t ih =>
      intro htm b hb hle
      by_cases hgt : m - t ≤ b
      · exact ih (by omega) b hb hgt
      · have hzero : ∑ a ∈ Finset.range m, h a * (Nat.choose a b : ZMod p) = 0 := hM b hb
        have hterm : ∀ a ∈ Finset.range m,
            h a * (Nat.choose a b : ZMod p) = if a = b then h b else 0 := by
          intro a ha
          have ha' : a < m := Finset.mem_range.mp ha
          split_ifs with hab
          · subst hab; simp
          · by_cases hlt : a < b
            · simp [Nat.choose_eq_zero_of_lt hlt]
            · have ha_ge : m - t ≤ a := by omega
              have ha0 : h a = 0 := ih (by omega) a ha' ha_ge
              simp [ha0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hzero
        simpa [Finset.mem_range, hb] using hzero
  intro b hb
  exact hdown m (le_refl m) b hb (by omega)

private lemma moments_zero_on_subset_implies_zero {p q : ℕ} (C : Finset ℕ)
    (hCsub : C ⊆ Finset.range q) (f : ℕ → ZMod p)
    (hM : ∀ j < q, M C f j = 0) :
    ∀ c ∈ C, f c = 0 := by
  classical
  let fpad : ℕ → ZMod p := fun x => if x ∈ C then f x else 0
  have hpad : ∀ j < q, ∑ b ∈ Finset.range q, fpad b * (Nat.choose b j : ZMod p) = 0 := by
    intro j hj
    have hsub := Finset.sum_subset hCsub (f := fun b => fpad b * (Nat.choose b j : ZMod p)) (by
      intro b _ hbnot; simp [fpad, hbnot])
    rw [← hsub]
    have hcongr : ∑ b ∈ C, fpad b * (Nat.choose b j : ZMod p) = M C f j := by
      refine Finset.sum_congr rfl fun b hb => by simp [fpad, hb]
    rw [hcongr, hM j hj]
  have hall := choose_moments_zero_implies_zero q fpad hpad
  intro c hc
  have h0 := hall c (Finset.mem_range.mp (hCsub hc))
  simpa [fpad, hc] using h0

private lemma M_sub {p : ℕ} (C : Finset ℕ) (f g : ℕ → ZMod p) (j : ℕ) :
    M C (fun x => f x - g x) j = M C f j - M C g j := by
  unfold M
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma M_sum {p : ℕ} {ι : Type*} (C : Finset ℕ) (s : Finset ι)
    (α : ι → ZMod p) (w : ι → ℕ → ZMod p) (j : ℕ) :
    M C (fun x => ∑ k ∈ s, α k * w k x) j = ∑ k ∈ s, α k * M C (w k) j := by
  unfold M
  have h1 : ∑ x ∈ C, (∑ k ∈ s, α k * w k x) * (Nat.choose x j : ZMod p) =
      ∑ x ∈ C, ∑ k ∈ s, α k * (w k x * (Nat.choose x j : ZMod p)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, sum_comm_zmod]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]

private lemma card_D_eq_card {p q : ℕ} [Fact (Nat.Prime p)] (C : Finset ℕ)
    (hCsub : C ⊆ Finset.range q)
    [DecidablePred (fun j => ∃ f : ℕ → ZMod p,
      (∀ i : ℕ, i < j → M C f i = 0) ∧ M C f j ≠ 0)] :
    ((Finset.range q).filter (fun j => ∃ f : ℕ → ZMod p,
      (∀ i : ℕ, i < j → M C f i = 0) ∧ M C f j ≠ 0)).card = C.card := by
  classical
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set D := (Finset.range q).filter (fun j => ∃ f : ℕ → ZMod p,
    (∀ i : ℕ, i < j → M C f i = 0) ∧ M C f j ≠ 0)
  have hex_norm : ∀ j ∈ D, ∃ w : ℕ → ZMod p,
      (∀ i < j, M C w i = 0) ∧ M C w j = 1 := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨f, hf0, hfne⟩
    refine ⟨fun x => (M C f j)⁻¹ * f x, ?_, ?_⟩
    · intro i hi
      have hlin : M C (fun x => (M C f j)⁻¹ * f x) i = (M C f j)⁻¹ * M C f i := by
        unfold M; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hlin, hf0 i hi, mul_zero]
    · have hlin : M C (fun x => (M C f j)⁻¹ * f x) j = (M C f j)⁻¹ * M C f j := by
        unfold M; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hlin, mul_comm, zmod_mul_inv_cancel hfne]
  let W : ℕ → ℕ → ZMod p := fun j =>
    if hj : j ∈ D then Classical.choose (hex_norm j hj) else fun _ => 0
  have hW_zero : ∀ j ∈ D, ∀ i < j, M C (W j) i = 0 := by
    intro j hj i hi
    have hspec := Classical.choose_spec (hex_norm j hj)
    have hWj : W j = Classical.choose (hex_norm j hj) := by simp [W, hj]
    rw [hWj]
    exact hspec.1 i hi
  have hW_one : ∀ j ∈ D, M C (W j) j = 1 := by
    intro j hj
    have hspec := Classical.choose_spec (hex_norm j hj)
    have hWj : W j = Classical.choose (hex_norm j hj) := by simp [W, hj]
    rw [hWj]
    exact hspec.2
  let Φ : (D → ZMod p) → (C → ZMod p) := fun α c =>
    ∑ j ∈ D.attach, α j * W j.1 c.1
  have hinj : Function.Injective Φ := by
    intro α β hαβ
    by_contra hne
    have hex_diff : ∃ j : D, α j ≠ β j := by
      by_contra hall
      apply hne
      funext j
      by_contra hne_j
      exact hall ⟨j, hne_j⟩
    let Sdiff := D.filter (fun j => ∃ hj : j ∈ D, α ⟨j, hj⟩ ≠ β ⟨j, hj⟩)
    have hSne : Sdiff.Nonempty := by
      rcases hex_diff with ⟨⟨j, hj⟩, hne_j⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨hj, hne_j⟩⟩⟩
    let j0 := Sdiff.min' hSne
    have hj0_mem : j0 ∈ Sdiff := Finset.min'_mem Sdiff hSne
    have hj0_D : j0 ∈ D := (Finset.mem_filter.mp hj0_mem).1
    have hj0_ne : α ⟨j0, hj0_D⟩ ≠ β ⟨j0, hj0_D⟩ := by
      rcases (Finset.mem_filter.mp hj0_mem).2 with ⟨_, h⟩
      exact h
    let diffFun : ℕ → ZMod p := fun x => ∑ j ∈ D.attach, (α j - β j) * W j.1 x
    have hdiff_zero_C : ∀ c ∈ C, diffFun c = 0 := by
      intro c hc
      have hce : Φ α ⟨c, hc⟩ = Φ β ⟨c, hc⟩ := congrFun hαβ ⟨c, hc⟩
      dsimp only [Φ] at hce
      dsimp only [diffFun]
      have hsub : ∑ j ∈ D.attach, (α j - β j) * W j.1 c =
          (∑ j ∈ D.attach, α j * W j.1 c) - (∑ j ∈ D.attach, β j * W j.1 c) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, hce, sub_self]
    have hM0 : M C diffFun j0 = 0 := by
      unfold M
      refine Finset.sum_eq_zero fun c hc => by rw [hdiff_zero_C c hc, zero_mul]
    rw [M_sum] at hM0
    have hcollapse :
        ∑ j ∈ D.attach, (α j - β j) * M C (W j.1) j0 =
          ∑ j ∈ D.attach, if j = ⟨j0, hj0_D⟩ then α ⟨j0, hj0_D⟩ - β ⟨j0, hj0_D⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hjeq
      · subst hjeq
        rw [hW_one j0 hj0_D, mul_one]
      · have hne_val : j.1 ≠ j0 := fun h => hjeq (Subtype.ext h)
        by_cases hlt : j.1 < j0
        · have hnotS : j.1 ∉ Sdiff := by
            intro hmem
            have hle := Finset.min'_le Sdiff j.1 hmem
            omega
          have heq_j : α j = β j := by
            by_contra hnej
            exact hnotS (Finset.mem_filter.mpr ⟨j.2, ⟨j.2, hnej⟩⟩)
          simp [heq_j]
        · have hgt : j0 < j.1 := by omega
          rw [hW_zero j.1 j.2 j0 hgt, mul_zero]
    rw [hcollapse, Finset.sum_ite_eq'] at hM0
    simp only [Finset.mem_attach, ↓reduceIte] at hM0
    exact hj0_ne (sub_eq_zero.mp hM0)
  have hsurj : Function.Surjective Φ := by
    intro g
    let f : ℕ → ZMod p := fun x => if hx : x ∈ C then g ⟨x, hx⟩ else 0
    have hind : ∀ t ≤ q, ∃ α : D → ZMod p,
        ∀ i < t, M C (fun x => f x - ∑ j ∈ D.attach, α j * W j.1 x) i = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ => 0, fun i hi => by omega⟩
      | succ t ih =>
        intro htq
        rcases ih (by omega) with ⟨α, hα⟩
        let r : ℕ → ZMod p := fun x => f x - ∑ j ∈ D.attach, α j * W j.1 x
        by_cases hrt : M C r t = 0
        · refine ⟨α, fun i hi => ?_⟩
          by_cases hit : i = t
          · subst hit; exact hrt
          · exact hα i (by omega)
        · have htD : t ∈ D :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r, hα, hrt⟩⟩
          let α' : D → ZMod p := fun j => α j + if j.1 = t then M C r t else 0
          refine ⟨α', fun i hi => ?_⟩
          have hr'_eq : ∀ x,
              f x - ∑ j ∈ D.attach, α' j * W j.1 x = r x - M C r t * W t x := by
            intro x
            have hsum_eq :
                ∑ j ∈ D.attach, α' j * W j.1 x =
                  (∑ j ∈ D.attach, α j * W j.1 x) + M C r t * W t x := by
              have hsplit : ∑ j ∈ D.attach, α' j * W j.1 x =
                  (∑ j ∈ D.attach, α j * W j.1 x) +
                    ∑ j ∈ D.attach, (if j = ⟨t, htD⟩ then M C r t * W t x else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [α']
                by_cases hjt : j = ⟨t, htD⟩
                · subst hjt; simp [add_mul]
                · have hne : j.1 ≠ t := fun h => hjt (Subtype.ext h)
                  simp [hjt, hne]
              rw [hsplit, Finset.sum_ite_eq']
              simp
            dsimp only [r]
            rw [hsum_eq]
            ring
          have hM_eq : M C (fun x => f x - ∑ j ∈ D.attach, α' j * W j.1 x) i =
              M C r i - M C r t * M C (W t) i := by
            have hcongr : M C (fun x => f x - ∑ j ∈ D.attach, α' j * W j.1 x) i =
                M C (fun x => r x - M C r t * W t x) i := by
              change (∑ x ∈ C, (f x - ∑ j ∈ D.attach, α' j * W j.1 x) * (Nat.choose x i : ZMod p)) =
                ∑ x ∈ C, (r x - M C r t * W t x) * (Nat.choose x i : ZMod p)
              refine Finset.sum_congr rfl fun x _ => by rw [hr'_eq x]
            rw [hcongr, M_sub]
            congr 1
            unfold M
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hM_eq]
          by_cases hit : i = t
          · subst hit
            rw [hW_one i htD, mul_one, sub_self]
          · have hilt : i < t := by omega
            rw [hα i hilt, hW_zero t htD i hilt, mul_zero, sub_self]
    rcases hind q (le_refl q) with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    funext c
    have h0 := moments_zero_on_subset_implies_zero C hCsub
      (fun x => f x - ∑ j ∈ D.attach, α j * W j.1 x) hα c.1 c.2
    have hfc : f c.1 = g c := by simp [f, c.2]
    dsimp only [Φ]
    rw [hfc] at h0
    exact (sub_eq_zero.mp h0).symm
  have hcard_eq : Fintype.card (D → ZMod p) = Fintype.card (C → ZMod p) :=
    Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card] at hcard_eq
  exact Nat.pow_right_injective hp.two_le hcard_eq

end Hpk18mPascalSumsAux

theorem Conjectures.Goldbach.Hpk18mPascalSums : (by
  classical
  exact
    ∀ (p k : ℕ), Nat.Prime p →
    let q := p^k
    let M := fun (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) =>
      ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)
    let D := fun (A : Finset ℕ) (n : ℕ) =>
      (Finset.range n).filter (fun j => ∃ f : ℕ → ZMod p,
        (∀ i : ℕ, i < j → M A f i = 0) ∧ M A f j ≠ 0)

    ∀ A B : Finset ℕ, A ⊆ Finset.range q → B ⊆ Finset.range q →
    let C := (A ×ˢ B).image (fun z => (z.1+z.2) % q)
    let S := ((D A q ×ˢ D B q).image (fun z => z.1+z.2)).filter (fun j => j < q)
    S ⊆ D C q ∧ (D C q).card = C.card) := by
  classical
  intro p k hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro q M D A B _ _ C S
  have hq_pos : 0 < q := pow_pos hp.pos k
  have hCsub : C ⊆ Finset.range q := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
  constructor
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_img, hs_lt⟩
    rcases Finset.mem_image.mp hs_img with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_product.mp hij with ⟨hiD, hjD⟩
    rcases (Finset.mem_filter.mp hiD).2 with ⟨f, hf0, hfne⟩
    rcases (Finset.mem_filter.mp hjD).2 with ⟨g, hg0, hgne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, ?_⟩
    let h : ℕ → ZMod p := fun c =>
      ∑ a ∈ A, ∑ b ∈ B, if (a + b) % q = c then f a * g b else 0
    have hM_conv : ∀ m < q,
        M C h m =
          ∑ uv ∈ Finset.antidiagonal m, M A f uv.1 * M B g uv.2 := by
      intro m hm
      have h1 : M C h m =
          ∑ a ∈ A, ∑ b ∈ B, f a * g b * (Nat.choose ((a + b) % q) m : ZMod p) := by
        dsimp only [M, h]
        have hstep1 :
            ∑ c ∈ C, (∑ a ∈ A, ∑ b ∈ B, if (a + b) % q = c then f a * g b else 0) *
              (Nat.choose c m : ZMod p) =
            ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B,
              if (a + b) % q = c then f a * g b * (Nat.choose c m : ZMod p) else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
        rw [hstep1, Hpk18mPascalSumsAux.sum_comm_zmod]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Hpk18mPascalSumsAux.sum_comm_zmod]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hmemC : (a + b) % q ∈ C :=
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
        have hite : ∀ c ∈ C,
            (if (a + b) % q = c then f a * g b * (Nat.choose c m : ZMod p) else 0) =
              if c = (a + b) % q then f a * g b * (Nat.choose ((a + b) % q) m : ZMod p) else 0 := by
          intro c _
          by_cases hce : c = (a + b) % q
          · subst hce; simp
          · have hne : (a + b) % q ≠ c := fun h => hce h.symm
            simp [hce, hne]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
        simp [hmemC]
      have h2 :
          ∑ a ∈ A, ∑ b ∈ B, f a * g b * (Nat.choose ((a + b) % q) m : ZMod p) =
          ∑ a ∈ A, ∑ b ∈ B, ∑ uv ∈ Finset.antidiagonal m,
            (f a * (Nat.choose a uv.1 : ZMod p)) * (g b * (Nat.choose b uv.2 : ZMod p)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Hpk18mPascalSumsAux.lucas_mod_pow hm]
        have hvm : (Nat.choose (a + b) m : ZMod p) =
            ∑ uv ∈ Finset.antidiagonal m,
              (Nat.choose a uv.1 : ZMod p) * (Nat.choose b uv.2 : ZMod p) := by
          rw [Nat.add_choose_eq, Nat.cast_sum]
          refine Finset.sum_congr rfl fun uv _ => by rw [Nat.cast_mul]
        rw [hvm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uv _ => by ring
      rw [h1, h2]
      have hswap1 :
          ∑ a ∈ A, ∑ b ∈ B, ∑ uv ∈ Finset.antidiagonal m,
            (f a * (Nat.choose a uv.1 : ZMod p)) * (g b * (Nat.choose b uv.2 : ZMod p)) =
          ∑ uv ∈ Finset.antidiagonal m, ∑ a ∈ A, ∑ b ∈ B,
            (f a * (Nat.choose a uv.1 : ZMod p)) * (g b * (Nat.choose b uv.2 : ZMod p)) := by
        have hinner :
            ∑ a ∈ A, ∑ b ∈ B, ∑ uv ∈ Finset.antidiagonal m,
              (f a * (Nat.choose a uv.1 : ZMod p)) * (g b * (Nat.choose b uv.2 : ZMod p)) =
            ∑ a ∈ A, ∑ uv ∈ Finset.antidiagonal m, ∑ b ∈ B,
              (f a * (Nat.choose a uv.1 : ZMod p)) * (g b * (Nat.choose b uv.2 : ZMod p)) :=
          Finset.sum_congr rfl fun _ _ => Hpk18mPascalSumsAux.sum_comm_zmod _ _ _
        rw [hinner, Hpk18mPascalSumsAux.sum_comm_zmod]
      rw [hswap1]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [← Finset.sum_mul_sum]
    refine ⟨h, ?_, ?_⟩
    · intro m hm
      rw [hM_conv m (lt_trans hm hs_lt)]
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hsum : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
      by_cases hlt : uv.1 < i
      · rw [hf0 uv.1 hlt, zero_mul]
      · have hv_lt : uv.2 < j := by omega
        rw [hg0 uv.2 hv_lt, mul_zero]
    · rw [hM_conv (i + j) hs_lt]
      have hsingle : ∀ uv ∈ Finset.antidiagonal (i + j),
          M A f uv.1 * M B g uv.2 =
            if uv = (i, j) then M A f i * M B g j else 0 := by
        intro uv huv
        have hsum : uv.1 + uv.2 = i + j := Finset.mem_antidiagonal.mp huv
        split_ifs with heq
        · subst heq; rfl
        · by_cases hlt : uv.1 < i
          · rw [hf0 uv.1 hlt, zero_mul]
          · have hv_lt : uv.2 < j := by
              have hne1 : uv.1 ≠ i := by
                intro h1
                apply heq
                exact Prod.ext h1 (by omega)
              omega
            rw [hg0 uv.2 hv_lt, mul_zero]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
      have hmem_ad : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
      simp only [hmem_ad, ↓reduceIte]
      exact Hpk18mPascalSumsAux.zmod_mul_ne_zero hfne hgne
  · exact Hpk18mPascalSumsAux.card_D_eq_card (p := p) C hCsub
