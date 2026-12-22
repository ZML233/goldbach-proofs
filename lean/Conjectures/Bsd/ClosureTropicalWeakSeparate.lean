import Mathlib

namespace ClosureTropicalAux

private structure Compat {A : Type*} [CommMonoid A] [SemilatticeSup A] (S : A → A → Prop) : Prop where
  le : ∀ a b : A, a ≤ b → S a b
  trans : ∀ a b c : A, S a b → S b c → S a c
  mul_right : ∀ a b c : A, S a b → S (a * c) (b * c)
  sup_left : ∀ a b c : A, S a c → S b c → S (a ⊔ b) c
  one_le : ∀ a : A, S 1 a

private lemma Compat.refl {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hS : Compat S) (a : A) : S a a := hS.le a a le_rfl

private lemma Compat.mul_left {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hS : Compat S) {a b : A} (c : A) (h : S a b) : S (c * a) (c * b) := by
  rw [mul_comm c a, mul_comm c b]
  exact hS.mul_right a b c h

private lemma Compat.mul_mul {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hS : Compat S) {a b c d : A} (h1 : S a b) (h2 : S c d) : S (a * c) (b * d) :=
  hS.trans _ _ _ (hS.mul_right a b c h1) (hS.mul_left b h2)

private lemma Compat.pow {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hS : Compat S) {a b : A} (h : S a b) (n : ℕ) : S (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp [hS.refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact hS.mul_mul ih h

private lemma Compat.pow_mono {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hS : Compat S) (a : A) {m n : ℕ} (hmn : m ≤ n) : S (a ^ m) (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  simpa using hS.mul_left (a ^ m) (hS.one_le (a ^ k))

private lemma sup_pow_le {A : Type*} [CommMonoid A] [SemilatticeSup A] {S : A → A → Prop}
    (hsup : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c) (hS : Compat S)
    {a b c d : A} (N : ℕ)
    (h : ∀ i j : ℕ, i + j = N → S (c * (a ^ i * b ^ j)) d) :
    S (c * (a ⊔ b) ^ N) d := by
  induction N generalizing c with
  | zero =>
    simpa using h 0 0 rfl
  | succ N ih =>
    have hmul : c * (a ⊔ b) ^ (N + 1) = (c * a) * (a ⊔ b) ^ N ⊔ (c * b) * (a ⊔ b) ^ N := by
      rw [pow_succ', mul_comm c ((a ⊔ b) * (a ⊔ b) ^ N), mul_assoc, hsup]
      congr 1 <;> ac_rfl
    rw [hmul]
    apply hS.sup_left
    · apply ih
      intro i j hij
      have h' := h (i + 1) j (by omega)
      have heq : c * a * (a ^ i * b ^ j) = c * (a ^ (i + 1) * b ^ j) := by
        rw [pow_succ']; ac_rfl
      rwa [heq]
    · apply ih
      intro i j hij
      have h' := h i (j + 1) (by omega)
      have heq : c * b * (a ^ i * b ^ j) = c * (a ^ i * b ^ (j + 1)) := by
        rw [pow_succ']; ac_rfl
      rwa [heq]

end ClosureTropicalAux

theorem Conjectures.Bsd.ClosureTropicalWeakSeparate : (by classical exact ∀ {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop} {u x y : A} (hsup : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c) (hR : (∀ x y : A, x ≤ y → R x y) ∧ (∀ x y z : A, R x y → R y z → R x z) ∧ (∀ x y z : A, R x y → R (x * z) (y * z)) ∧ (∀ x y z : A, R x z → R y z → R (x ⊔ y) z) ∧ (∀ x : A, R 1 x)) (hu : ∀ x : A, ∃ n : ℕ, R x (u ^ n)) (h : ¬ ∃ c : A, R (x * c) (y * c)), ∃ v : A → ℝ, ((∀ a b : A, R a b → v a ≤ v b) ∧ (∀ a b : A, v (a * b) = v a + v b) ∧ (∀ a b : A, v (a ⊔ b) = max (v a) (v b))) ∧ v u = 1 ∧ v y ≤ v x) := by
  classical
  intro A _ _ R u x y hsup hR hu h
  have hRc : ClosureTropicalAux.Compat R := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  let Good (S : A → A → Prop) : Prop :=
    ClosureTropicalAux.Compat S ∧ (∀ a b, R a b → S a b) ∧ ¬ ∃ c : A, S (x * c) (y * c)
  have hRgood : Good R := ⟨hRc, fun _ _ hab => hab, h⟩
  have hzorn : ∃ S, Good S ∧ ∀ T, Good T → (∀ a b, S a b → T a b) → ∀ a b, T a b → S a b := by
    obtain ⟨S, _, hSgood, hmax⟩ := zorn_le_nonempty₀ {S : A → A → Prop | Good S} (by
      intro C hCG hCchain S₀ hS₀C
      let U : A → A → Prop := fun a b => ∃ S ∈ C, S a b
      have hUgood : Good U := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro a b hab; exact ⟨S₀, hS₀C, (hCG hS₀C).1.le a b hab⟩
        · rintro a b c ⟨S₁, hS₁, h1⟩ ⟨S₂, hS₂, h2⟩
          rcases hCchain.total hS₁ hS₂ with h12 | h21
          · exact ⟨S₂, hS₂, (hCG hS₂).1.trans a b c (h12 a b h1) h2⟩
          · exact ⟨S₁, hS₁, (hCG hS₁).1.trans a b c h1 (h21 b c h2)⟩
        · rintro a b c ⟨S₁, hS₁, h1⟩
          exact ⟨S₁, hS₁, (hCG hS₁).1.mul_right a b c h1⟩
        · rintro a b c ⟨S₁, hS₁, h1⟩ ⟨S₂, hS₂, h2⟩
          rcases hCchain.total hS₁ hS₂ with h12 | h21
          · exact ⟨S₂, hS₂, (hCG hS₂).1.sup_left a b c (h12 a c h1) h2⟩
          · exact ⟨S₁, hS₁, (hCG hS₁).1.sup_left a b c h1 (h21 b c h2)⟩
        · intro a; exact ⟨S₀, hS₀C, (hCG hS₀C).1.one_le a⟩
        · intro a b hab; exact ⟨S₀, hS₀C, (hCG hS₀C).2.1 a b hab⟩
        · rintro ⟨c, S₁, hS₁, hc⟩
          exact (hCG hS₁).2.2 ⟨c, hc⟩
      exact ⟨U, hUgood, fun S hSC a b hab => ⟨S, hSC, hab⟩⟩) R hRgood
    exact ⟨S, hSgood, fun T hTgood hle => hmax hTgood hle⟩
  obtain ⟨S, ⟨hSc, hRS, hSbad⟩, hSmax⟩ := hzorn
  have hScancel : ∀ {a b c : A}, S (a * c) (b * c) → S a b := by
    let Cat : A → A → Prop := fun a b => ∃ c : A, S (a * c) (b * c)
    have hCat_good : Good Cat := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a b hab; exact ⟨1, by simpa using hSc.le a b hab⟩
      · rintro a b d ⟨c₁, h1⟩ ⟨c₂, h2⟩
        refine ⟨c₁ * c₂, hSc.trans _ (b * (c₁ * c₂)) _ ?_ ?_⟩
        · have h1' := hSc.mul_right _ _ c₂ h1; simpa [mul_assoc] using h1'
        · have h2' := hSc.mul_right _ _ c₁ h2
          have heq1 : b * c₂ * c₁ = b * (c₁ * c₂) := by ac_rfl
          have heq2 : d * c₂ * c₁ = d * (c₁ * c₂) := by ac_rfl
          rwa [heq1, heq2] at h2'
      · rintro a b z ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hc' := hSc.mul_right _ _ z hc
        have heq1 : a * c * z = a * z * c := by ac_rfl
        have heq2 : b * c * z = b * z * c := by ac_rfl
        rwa [heq1, heq2] at hc'
      · rintro a b d ⟨c₁, h1⟩ ⟨c₂, h2⟩
        refine ⟨c₁ * c₂, ?_⟩
        rw [hsup]
        apply hSc.sup_left
        · have h1' := hSc.mul_right _ _ c₂ h1; simpa [mul_assoc] using h1'
        · have h2' := hSc.mul_right _ _ c₁ h2
          have heq1 : b * c₂ * c₁ = b * (c₁ * c₂) := by ac_rfl
          have heq2 : d * c₂ * c₁ = d * (c₁ * c₂) := by ac_rfl
          rwa [heq1, heq2] at h2'
      · intro a; exact ⟨1, by simpa using hSc.one_le a⟩
      · intro a b hab; exact ⟨1, by simpa using hRS a b hab⟩
      · rintro ⟨c₁, c₂, hc⟩
        exact hSbad ⟨c₁ * c₂, by simpa [mul_assoc] using hc⟩
    intro a b c h
    exact hSmax Cat hCat_good (fun p q hpq => ⟨1, by simpa using hpq⟩) a b ⟨c, h⟩
  have hStotal : ∀ a b : A, S a b ∨ S b a := by
    intro a b
    by_contra hneither
    push Not at hneither
    have hadj : ∀ (p q : A), ¬ S p q → ∃ n : ℕ, S (x * q ^ n) (y * (p ⊔ q) ^ n) := by
      intro p q hnpq
      let T : A → A → Prop := fun s t => ∃ n : ℕ, S (s * q ^ n) (t * (p ⊔ q) ^ n)
      have hTc : ClosureTropicalAux.Compat T := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s t hst; exact ⟨0, by simpa using hSc.le s t hst⟩
        · rintro s t w ⟨m, h1⟩ ⟨n, h2⟩
          refine ⟨m + n, ?_⟩
          have h1' := hSc.mul_right _ _ (q ^ n) h1
          have h2' := hSc.mul_right _ _ ((p ⊔ q) ^ m) h2
          have heq1 : s * q ^ m * q ^ n = s * q ^ (m + n) := by rw [pow_add, mul_assoc]
          have heq2 : t * (p ⊔ q) ^ m * q ^ n = t * q ^ n * (p ⊔ q) ^ m := by ac_rfl
          have heq3 : w * (p ⊔ q) ^ n * (p ⊔ q) ^ m = w * (p ⊔ q) ^ (m + n) := by rw [pow_add]; ac_rfl
          rw [heq1, heq2] at h1'
          rw [heq3] at h2'
          exact hSc.trans _ _ _ h1' h2'
        · rintro s t z ⟨n, hn⟩
          refine ⟨n, ?_⟩
          have hn' := hSc.mul_right _ _ z hn
          have heq1 : s * q ^ n * z = s * z * q ^ n := by ac_rfl
          have heq2 : t * (p ⊔ q) ^ n * z = t * z * (p ⊔ q) ^ n := by ac_rfl
          rwa [heq1, heq2] at hn'
        · rintro s t w ⟨m, h1⟩ ⟨n, h2⟩
          refine ⟨m + n, ?_⟩
          rw [hsup]
          apply hSc.sup_left
          · have h1' := hSc.mul_right _ _ (q ^ n) h1
            have hqle : S (q ^ n) ((p ⊔ q) ^ n) := hSc.pow (hSc.le q (p ⊔ q) le_sup_right) n
            have h1'' := hSc.trans _ _ _ h1' (hSc.mul_left (w * (p ⊔ q) ^ m) hqle)
            have heq1 : s * q ^ m * q ^ n = s * q ^ (m + n) := by rw [pow_add, mul_assoc]
            have heq2 : w * (p ⊔ q) ^ m * (p ⊔ q) ^ n = w * (p ⊔ q) ^ (m + n) := by rw [pow_add, mul_assoc]
            rwa [heq1, heq2] at h1''
          · have h2' := hSc.mul_right _ _ (q ^ m) h2
            have hqle : S (q ^ m) ((p ⊔ q) ^ m) := hSc.pow (hSc.le q (p ⊔ q) le_sup_right) m
            have h2'' := hSc.trans _ _ _ h2' (hSc.mul_left (w * (p ⊔ q) ^ n) hqle)
            have heq1 : t * q ^ n * q ^ m = t * q ^ (m + n) := by rw [pow_add]; ac_rfl
            have heq2 : w * (p ⊔ q) ^ n * (p ⊔ q) ^ m = w * (p ⊔ q) ^ (m + n) := by rw [pow_add]; ac_rfl
            rwa [heq1, heq2] at h2''
        · intro s; exact ⟨0, by simpa using hSc.one_le s⟩
      have hTpq : T p q := ⟨1, by
        simp only [pow_one]
        rw [mul_comm q (p ⊔ q)]
        exact hSc.mul_right p (p ⊔ q) q (hSc.le p (p ⊔ q) le_sup_left)⟩
      have hTnotgood : ¬ Good T := fun hTgood =>
        hnpq (hSmax T hTgood (fun s t hst => ⟨0, by simpa using hst⟩) p q hTpq)
      have hTbad : ∃ c : A, T (x * c) (y * c) := by
        by_contra hno
        exact hTnotgood ⟨hTc, fun s t hst => ⟨0, by simpa using hRS s t hst⟩, hno⟩
      obtain ⟨c, n, hcn⟩ := hTbad
      refine ⟨n, hScancel (c := c) ?_⟩
      have heq1 : x * c * q ^ n = x * q ^ n * c := by ac_rfl
      have heq2 : y * c * (p ⊔ q) ^ n = y * (p ⊔ q) ^ n * c := by ac_rfl
      rwa [heq1, heq2] at hcn
    obtain ⟨n₁, hn₁⟩ := hadj a b hneither.1
    obtain ⟨n₂, hn₂⟩ := hadj b a hneither.2
    rw [sup_comm b a] at hn₂
    have hN : S (x * (a ⊔ b) ^ (n₁ + n₂)) (y * (a ⊔ b) ^ (n₁ + n₂)) := by
      apply ClosureTropicalAux.sup_pow_le hsup hSc (n₁ + n₂)
      intro i j hij
      by_cases hi : n₂ ≤ i
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 : S (x * a ^ n₂ * (a ^ k * b ^ j)) (y * (a ⊔ b) ^ n₂ * ((a ⊔ b) ^ k * (a ⊔ b) ^ j)) :=
          hSc.mul_mul hn₂ (hSc.mul_mul (hSc.pow (hSc.le a (a ⊔ b) le_sup_left) k)
            (hSc.pow (hSc.le b (a ⊔ b) le_sup_right) j))
        have heq1 : x * a ^ n₂ * (a ^ k * b ^ j) = x * (a ^ (n₂ + k) * b ^ j) := by
          rw [pow_add]; ac_rfl
        have heq2 : y * (a ⊔ b) ^ n₂ * ((a ⊔ b) ^ k * (a ⊔ b) ^ j) = y * (a ⊔ b) ^ (n₁ + n₂) := by
          rw [← hij, pow_add, pow_add]; ac_rfl
        rwa [heq1, heq2] at h1
      · have hj : n₁ ≤ j := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
        have h1 : S (x * b ^ n₁ * (a ^ i * b ^ k)) (y * (a ⊔ b) ^ n₁ * ((a ⊔ b) ^ i * (a ⊔ b) ^ k)) :=
          hSc.mul_mul hn₁ (hSc.mul_mul (hSc.pow (hSc.le a (a ⊔ b) le_sup_left) i)
            (hSc.pow (hSc.le b (a ⊔ b) le_sup_right) k))
        have heq1 : x * b ^ n₁ * (a ^ i * b ^ k) = x * (a ^ i * b ^ (n₁ + k)) := by
          rw [pow_add]; ac_rfl
        have heq2 : y * (a ⊔ b) ^ n₁ * ((a ⊔ b) ^ i * (a ⊔ b) ^ k) = y * (a ⊔ b) ^ (n₁ + n₂) := by
          rw [← hij, pow_add, pow_add]; ac_rfl
        rwa [heq1, heq2] at h1
    exact hSbad ⟨(a ⊔ b) ^ (n₁ + n₂), hN⟩
  have hSu1 : ¬ S u 1 := by
    intro hu1
    obtain ⟨m, hm⟩ := hu x
    have hxm : S x (u ^ m) := hRS x (u ^ m) hm
    have hum1 : S (u ^ m) 1 := by simpa using hSc.pow hu1 m
    have hx1 : S x 1 := hSc.trans _ _ _ hxm hum1
    have hxy : S x y := hSc.trans _ _ _ hx1 (hSc.one_le y)
    exact hSbad ⟨1, by simpa using hxy⟩
  have hpow_u : ∀ p q : ℕ, S (u ^ p) (u ^ q) → p ≤ q := by
    intro p q hpq
    by_contra hgt
    have hlt : q < p := not_le.mp hgt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, add_assoc, pow_add] at hpq
    have h1 : S (u ^ (k + 1) * u ^ q) (1 * u ^ q) := by simpa [mul_comm] using hpq
    have h2 : S (u ^ (k + 1)) 1 := hScancel h1
    have h3 : S u (u ^ (k + 1)) := by
      have := hSc.pow_mono u (Nat.succ_le_succ (Nat.zero_le k))
      simpa using this
    exact hSu1 (hSc.trans _ _ _ h3 h2)
  let Qset (a : A) : Set ℝ := {r : ℝ | ∃ p q : ℕ, 0 < q ∧ r = (p : ℝ) / q ∧ S (u ^ p) (a ^ q)}
  let v : A → ℝ := fun a => sSup (Qset a)
  have hQne : ∀ a : A, (Qset a).Nonempty := fun a =>
    ⟨0, 0, 1, Nat.zero_lt_one, by simp, by simpa using hSc.one_le a⟩
  have hQbdd : ∀ a : A, BddAbove (Qset a) := by
    intro a
    obtain ⟨N, hN⟩ := hu a
    refine ⟨(N : ℝ), ?_⟩
    rintro r ⟨p, q, hq, rfl, hpq⟩
    have h1 : S (u ^ p) (u ^ (N * q)) := by
      have haq : S (a ^ q) ((u ^ N) ^ q) := hSc.pow (hRS a (u ^ N) hN) q
      rw [← pow_mul] at haq
      exact hSc.trans _ _ _ hpq haq
    have hle : p ≤ N * q := hpow_u p (N * q) h1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [div_le_iff₀ hq_pos]
    exact_mod_cast hle
  have hv_monoS : ∀ {a b : A}, S a b → v a ≤ v b := by
    intro a b hab
    apply csSup_le (hQne a)
    rintro r ⟨p, q, hq, rfl, hpq⟩
    exact le_csSup (hQbdd b) ⟨p, q, hq, rfl, hSc.trans _ _ _ hpq (hSc.pow hab q)⟩
  have hv_le_of_pow : ∀ {a : A} {p q : ℕ}, 0 < q → S (a ^ q) (u ^ p) → v a ≤ (p : ℝ) / q := by
    intro a p q hq haq
    apply csSup_le (hQne a)
    rintro r ⟨p', q', hq', rfl, hpq'⟩
    have h1 : S (u ^ (p' * q)) (u ^ (p * q')) := by
      have hleft : S ((u ^ p') ^ q) ((a ^ q') ^ q) := hSc.pow hpq' q
      have hright : S ((a ^ q) ^ q') ((u ^ p) ^ q') := hSc.pow haq q'
      rw [← pow_mul, ← pow_mul] at hleft hright
      rw [mul_comm q' q] at hleft
      exact hSc.trans _ _ _ hleft hright
    have hle : p' * q ≤ p * q' := hpow_u _ _ h1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
    rw [div_le_div_iff₀ hq'_pos hq_pos]
    exact_mod_cast hle
  have hv_u : v u = 1 := by
    apply le_antisymm
    · exact (hv_le_of_pow (p := 1) (q := 1) Nat.zero_lt_one (by simpa using hSc.refl u)).trans_eq (by simp)
    · exact (by simp : (1 : ℝ) = (1 : ℕ) / (1 : ℕ)) ▸
        le_csSup (hQbdd u) ⟨1, 1, Nat.zero_lt_one, rfl, by simpa using hSc.refl u⟩
  have hv_mul : ∀ a b : A, v (a * b) = v a + v b := by
    intro a b
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hrat : ∀ z : A, ∃ p q : ℕ, 0 < q ∧ v z < (p : ℝ) / q ∧ (p : ℝ) / q < v z + ε / 2 := by
        intro z
        have hv0 : 0 ≤ v z := le_csSup (hQbdd z) ⟨0, 1, Nat.zero_lt_one, by simp, by simpa using hSc.one_le z⟩
        obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
        have hq_pos : 0 < q := by
          have : (0 : ℝ) < q := lt_trans (div_pos two_pos hε) hq
          exact_mod_cast this
        have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
        let p : ℕ := Nat.floor (v z * q) + 1
        refine ⟨p, q, hq_pos, ?_, ?_⟩
        · rw [lt_div_iff₀ hqR]
          simpa [p] using Nat.lt_floor_add_one (v z * q)
        · have hfl : (Nat.floor (v z * q) : ℝ) ≤ v z * q := Nat.floor_le (mul_nonneg hv0 (le_of_lt hqR))
          have h1q : (1 : ℝ) / q < ε / 2 := by
            rw [div_lt_iff₀ hqR]
            have := (div_lt_iff₀ hε).mp hq
            linarith
          have hp_cast : (p : ℝ) = (Nat.floor (v z * q) : ℝ) + 1 := by simp [p]
          rw [hp_cast, add_div]
          have hfl_div : (Nat.floor (v z * q) : ℝ) / q ≤ v z := (div_le_iff₀ hqR).mpr hfl
          linarith
      obtain ⟨p₁, q₁, hq₁, hlt₁, hup₁⟩ := hrat a
      obtain ⟨p₂, q₂, hq₂, hlt₂, hup₂⟩ := hrat b
      have ha_le : S (a ^ q₁) (u ^ p₁) := by
        rcases hStotal (u ^ p₁) (a ^ q₁) with h1 | h2
        · exfalso
          exact not_lt_of_ge (le_csSup (hQbdd a) ⟨p₁, q₁, hq₁, rfl, h1⟩) hlt₁
        · exact h2
      have hb_le : S (b ^ q₂) (u ^ p₂) := by
        rcases hStotal (u ^ p₂) (b ^ q₂) with h1 | h2
        · exfalso
          exact not_lt_of_ge (le_csSup (hQbdd b) ⟨p₂, q₂, hq₂, rfl, h1⟩) hlt₂
        · exact h2
      have hab_le : S ((a * b) ^ (q₁ * q₂)) (u ^ (p₁ * q₂ + p₂ * q₁)) := by
        rw [mul_pow, pow_add]
        have h1 : S ((a ^ q₁) ^ q₂) ((u ^ p₁) ^ q₂) := hSc.pow ha_le q₂
        have h2 : S ((b ^ q₂) ^ q₁) ((u ^ p₂) ^ q₁) := hSc.pow hb_le q₁
        rw [← pow_mul, ← pow_mul] at h1 h2
        rw [mul_comm q₂ q₁] at h2
        exact hSc.mul_mul h1 h2
      have hle := hv_le_of_pow (Nat.mul_pos hq₁ hq₂) hab_le
      have hq₁R : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
      have hq₂R : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
      have hdiv_eq : ((p₁ * q₂ + p₂ * q₁ : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) = (p₁ : ℝ) / q₁ + (p₂ : ℝ) / q₂ := by
        push_cast
        field_simp [hq₁R.ne', hq₂R.ne']
      rw [hdiv_eq] at hle
      linarith
    · have h1 : ∀ r₁ ∈ Qset a, ∀ r₂ ∈ Qset b, r₁ + r₂ ≤ v (a * b) := by
        rintro _ ⟨p₁, q₁, hq₁, rfl, h1⟩ _ ⟨p₂, q₂, hq₂, rfl, h2⟩
        have hmul : S (u ^ (p₁ * q₂ + p₂ * q₁)) ((a * b) ^ (q₁ * q₂)) := by
          rw [mul_pow, pow_add]
          have ha' : S ((u ^ p₁) ^ q₂) ((a ^ q₁) ^ q₂) := hSc.pow h1 q₂
          have hb' : S ((u ^ p₂) ^ q₁) ((b ^ q₂) ^ q₁) := hSc.pow h2 q₁
          rw [← pow_mul, ← pow_mul] at ha' hb'
          rw [mul_comm q₂ q₁] at hb'
          exact hSc.mul_mul ha' hb'
        have hmem := le_csSup (hQbdd (a * b)) ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, Nat.mul_pos hq₁ hq₂, rfl, hmul⟩
        have hq₁R : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
        have hq₂R : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
        have hdiv_eq : ((p₁ * q₂ + p₂ * q₁ : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) = (p₁ : ℝ) / q₁ + (p₂ : ℝ) / q₂ := by
          push_cast
          field_simp [hq₁R.ne', hq₂R.ne']
        rwa [hdiv_eq] at hmem
      have h2 : ∀ r₁ ∈ Qset a, r₁ + v b ≤ v (a * b) := fun r₁ hr₁ => by
        rw [← le_sub_iff_add_le']
        exact csSup_le (hQne b) (fun r₂ hr₂ => le_sub_iff_add_le'.mpr (h1 r₁ hr₁ r₂ hr₂))
      rw [← le_sub_iff_add_le]
      exact csSup_le (hQne a) (fun r₁ hr₁ => le_sub_iff_add_le.mpr (h2 r₁ hr₁))
  have hv_sup : ∀ a b : A, v (a ⊔ b) = max (v a) (v b) := by
    intro a b
    apply le_antisymm
    · rcases hStotal a b with hab | hba
      · exact le_trans (hv_monoS (hSc.sup_left a b b hab (hSc.refl b))) (le_max_right _ _)
      · exact le_trans (hv_monoS (hSc.sup_left a b a (hSc.refl a) hba)) (le_max_left _ _)
    · exact max_le (hv_monoS (hSc.le a (a ⊔ b) le_sup_left)) (hv_monoS (hSc.le b (a ⊔ b) le_sup_right))
  have hSyx : S y x := by
    rcases hStotal x y with hxy | hyx
    · exact False.elim (hSbad ⟨1, by simpa using hxy⟩)
    · exact hyx
  exact ⟨v, ⟨fun a b hab => hv_monoS (hRS a b hab), hv_mul, hv_sup⟩, hv_u, hv_monoS hSyx⟩
