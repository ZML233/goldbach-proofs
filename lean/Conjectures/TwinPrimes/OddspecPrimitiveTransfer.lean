import Conjectures.TwinPrimes.OddpairEulerRemoval
import Conjectures.TwinPrimes.OddspecRowDilation
import Conjectures.TwinPrimes.OddspecDivisorBudget
import Conjectures.TwinPrimes.OddspecLevelSieve

open Polynomial Finset PolyRows
open scoped Classical

namespace TPPrimitiveTransfer

noncomputable section

private lemma columns {ι β : Type} (X : Finset ι) (D : Finset β)
    (p : ι → β → Prop) [∀ x b, Decidable (p x b)] (w : ι → β → ℂ) (K : ℝ)
    (h : ∀ b ∈ D, (∑ x ∈ X.filter (fun x => p x b), ‖w x b‖^2) ≤ K) :
    (∑ x ∈ X, ‖∑ b ∈ D.filter (p x), w x b‖^2) ≤ (D.card : ℝ)^2 * K := by
  calc
    _ ≤ ∑ x ∈ X, (D.card : ℝ) * ∑ b ∈ D.filter (p x), ‖w x b‖^2 := by
      refine sum_le_sum fun x _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      refine (sq_sum_le_card_mul_sum_sq (s := D.filter (p x)) (f := fun b => ‖w x b‖)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
    _ = (D.card : ℝ) * ∑ b ∈ D, ∑ x ∈ X.filter (fun x => p x b), ‖w x b‖^2 := by
      rw [← Finset.mul_sum]
      simp_rw [sum_filter]
      rw [sum_comm]
    _ ≤ (D.card : ℝ) * ∑ _b ∈ D, K := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]

private def expo (r d i j : ℕ) (a : ℝ) : ℝ :=
  2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + a * (d : ℝ))

private lemma weight (r d i j b : ℕ) (q C a L : ℝ)
    (hq : 1 ≤ q) (hc : 0 ≤ C) (ha : 0 ≤ a) (hl : 0 ≤ L) (hb : b ≤ d) :
    (q^b)^2 * (C*q^expo r (d-b) (i-b) j a * L) ≤ C*q^expo r d i j a * L := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  calc
    _ = C * (q ^ ((b*2 : ℕ) : ℝ) * q^expo r (d-b) (i-b) j a) * L := by
      rw [Real.rpow_natCast, pow_mul]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq ?_) hc) hl
      have hi : ((i-b-r : ℕ) : ℝ) ≤ ((i-r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      unfold expo
      rw [Nat.cast_sub hb]
      push_cast
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) b)]

private lemma absorb (r d i j h : ℕ) (q C D a L : ℝ)
    (hq : 1 ≤ q) (hc : 0 ≤ C) (ha : 0 ≤ a) (hl : 0 ≤ L) (hh : h ≤ 2*d) :
    (D*q^((a/4)*(h:ℝ)))^2 * (C*q^expo r d i j (a/2) * L) ≤
      D^2*C*q^expo r d i j a * L := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  calc
    _ = D^2*C*(q^((a/4)*(h:ℝ)) * q^((a/4)*(h:ℝ)) * q^expo r d i j (a/2)) * L := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq ?_) (by positivity)) hl
      have hh' : (h:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hh
      unfold expo
      nlinarith [mul_le_mul_of_nonneg_left hh' ha]

variable {F : Type} [Field F] [Fintype F]

private def rows (F : Type) [Field F] [Fintype F] (i : ℕ) : Finset (Fin i → F) :=
  univ.filter (fun x => V x ≠ 0)

private lemma single (ho : Odd (Fintype.card F)) (r d i j : ℕ)
    (Q H B : Polynomial F) (q C a L : ℝ)
    (hq : 1 ≤ q) (hc : 0 ≤ C) (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hH : H ≠ 0) (hcop : IsCoprime Q H) (hsize : i+j+H.natDegree ≤ 2*d)
    (A : ℕ → Polynomial F → Polynomial F → ℂ)
    (hA : ∀ (t k : ℕ) (G : Polynomial F), G ≠ 0 → IsCoprime Q G →
      1 ≤ k → k+j+G.natDegree ≤ 2*t →
      (∑ y ∈ rows F k, ‖A t G (V y)‖^2) ≤ C*q^expo r t k j a * L)
    (hB : B ∈ OddEulerRemoval.divs H) :
    (∑ x ∈ (rows F i).filter (fun x => B ∣ V x ∧ B.natDegree ≤ d),
      ‖(UniqueFactorizationMonoid.moebius B : ℂ)*(q:ℂ)^B.natDegree *
        A (d-B.natDegree) (H /ₘ B) (V x /ₘ B)‖^2) ≤ C*q^expo r d i j a * L := by
  have hp := zero_lt_one.trans_le hq
  rcases ((rows F i).filter (fun x => B ∣ V x ∧ B.natDegree ≤ d)).eq_empty_or_nonempty
    with he | ⟨x, hx⟩
  · rw [he, sum_empty]
    positivity
  obtain ⟨hx', hdv, hbd⟩ := mem_filter.mp hx
  have hnx : V x ≠ 0 := (mem_filter.mp hx').2
  have hbi := lt_of_le_of_lt (natDegree_le_of_dvd hdv hnx) (short hnx)
  have mb : B.Monic ∧ B ∣ H := by
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hB
    obtain ⟨hy, hd⟩ := mem_filter.mp hk
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    exact ⟨(OddEulerRemoval.spec y).1, hd⟩
  have heq := OddEulerRemoval.mul_divByMonic_eq mb.1 mb.2
  have hn : H /ₘ B ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact hH heq.symm
  have hdeg := natDegree_mul mb.1.ne_zero hn
  rw [heq] at hdeg
  have hd : H /ₘ B ∣ H := ⟨B, by rw [mul_comm, heq]⟩
  have hs := hA (d-B.natDegree) (i-B.natDegree) (H /ₘ B) hn
    (hcop.of_isCoprime_of_dvd_right hd) (by omega) (by omega)
  let z : ℂ := (UniqueFactorizationMonoid.moebius B : ℂ) * (q:ℂ)^B.natDegree
  have hz : ‖z‖ ≤ q^B.natDegree := by
    have hm : ‖(UniqueFactorizationMonoid.moebius B : ℂ)‖ ≤ 1 := by
      by_cases h : Squarefree B
      · simp [h.moebius_eq, norm_pow]
      · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    unfold z
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_left (by positivity) hm
  have he : (rows F i).filter (fun x => B ∣ V x ∧ B.natDegree ≤ d) =
      (univ : Finset (Fin i → F)).filter (fun x => V x ≠ 0 ∧ B ∣ V x) := by
    ext y
    simp [rows, hbd]
  rw [he]
  let W := fun m : Polynomial F => ‖z * A (d-B.natDegree) (H /ₘ B) m‖^2
  refine (Conjectures.TwinPrimes.OddspecRowDilation F ho B i W mb.1 hbi).le.trans ?_
  refine le_trans ?_ (weight r d i j B.natDegree q C a L hq hc ha hl hbd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg (q^B.natDegree)))
  rw [Finset.mul_sum]
  change (∑ y ∈ rows F (i-B.natDegree), W (V y)) ≤ _
  refine sum_le_sum fun y _ => ?_
  unfold W
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) (sq_nonneg _)

end
end TPPrimitiveTransfer

open TPPrimitiveTransfer

set_option maxHeartbeats 1800000 in

theorem Conjectures.TwinPrimes.OddspecPrimitiveTransfer : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
        ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
(∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  U (mkM d c) H (mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2) →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2)) := by
  classical
  intro F _ _ ψ ho hψ q mkV mkM resChar modInv Kl U hu ε hε
  obtain ⟨C, hc, hC⟩ := hu (ε/2) (by positivity)
  obtain ⟨D, hd, hD⟩ := Conjectures.TwinPrimes.OddspecDivisorBudget F ho (ε/4)
    (by positivity)
  refine ⟨D^2*C, by positivity, ?_⟩
  intro r d i j Q H hH hcop _ _ hsize f
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have hp := zero_lt_one.trans_le hq
  let L := ∑ l : Fin j → F, ‖f l‖^2
  have hl : 0 ≤ L := by unfold L; positivity
  let S := fun t : ℕ => (univ : Finset (Fin t → F)).filter
    (fun x => mkM r Q ∣ mkM t x)
  let T := fun (t : ℕ) (G m l : Polynomial F) => ∑ c ∈ S t, U (mkM t c) G m l
  let A := fun (t : ℕ) (G m : Polynomial F) => ∑ l : Fin j → F, T t G m (V l) * f l
  let R := fun (m l : Polynomial F) => ∑ c ∈ S d, Kl (mkM d c) (H*m) l
  let G := fun m : Polynomial F => ∑ l : Fin j → F, R m (V l) * f l
  let z := fun B : Polynomial F => (UniqueFactorizationMonoid.moebius B : ℂ) *
    (q:ℂ)^B.natDegree
  have hA (t k : ℕ) (J : Polynomial F) (hn : J ≠ 0) (hcq : IsCoprime (mkM r Q) J)
      (hk : 1 ≤ k) (hs : k+j+J.natDegree ≤ 2*t) :
      (∑ y ∈ rows F k, ‖A t J (V y)‖^2) ≤ C*q^expo r t k j (ε/2) * L := by
    by_cases ht : r ≤ t
    · exact hC r t k j Q J hn hcq ht hk hs f
    · have he : S t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hq' : OddEulerRemoval.M Q ∣ OddEulerRemoval.M x := (mem_filter.mp hx).2
        have h := natDegree_le_of_dvd hq' (OddEulerRemoval.spec x).1.ne_zero
        rw [(OddEulerRemoval.spec Q).2, (OddEulerRemoval.spec x).2] at h
        exact ht h
      have hz (m : Polynomial F) : A t J m = 0 := by simp [A, T, he]
      simp_rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
      positivity
  have expand (m : Polynomial F) :
      G m = ∑ B ∈ (OddEulerRemoval.divs H).filter (fun B => B ∣ m ∧ B.natDegree ≤ d),
        z B * A (d-B.natDegree) (H /ₘ B) (m /ₘ B) := by
    have hh (l : Polynomial F) :
        R m l = ∑ B ∈ (OddEulerRemoval.divs H).filter (fun B => B ∣ m ∧ B.natDegree ≤ d),
          z B * T (d-B.natDegree) (H /ₘ B) (m /ₘ B) l :=
      Conjectures.TwinPrimes.OddspecLevelSieve F ψ ho hψ (mkM r Q) H m l d
        (OddEulerRemoval.spec Q).1 hH hcop
    unfold G A
    simp_rw [hh, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [sum_comm]
  change (∑ x ∈ rows F i, ‖G (V x)‖^2) ≤ D^2*C*q^expo r d i j ε * L
  simp_rw [expand]
  let w := fun (x : Fin i → F) (B : Polynomial F) =>
    z B * A (d-B.natDegree) (H /ₘ B) (V x /ₘ B)
  let K := C*q^expo r d i j (ε/2) * L
  have hk : 0 ≤ K := by unfold K; positivity
  refine (columns (rows F i) (OddEulerRemoval.divs H)
    (fun x B => B ∣ V x ∧ B.natDegree ≤ d) w K (fun B hB =>
      single ho r d i j (mkM r Q) H B q C (ε/2) L hq hc.le (by positivity) hl
        hH hcop hsize A hA hB)).trans ?_
  refine le_trans ?_ (absorb r d i j H.natDegree q C D ε L hq hc.le hε.le hl (by omega))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hD H hH) 2) hk
