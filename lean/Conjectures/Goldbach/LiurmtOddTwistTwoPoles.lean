import Mathlib

open Finset

namespace FerrCoset

variable {N : ℕ} [NeZero N]

noncomputable def annDual (H : Subgroup (ZMod N)ˣ) :
    Subgroup (DirichletCharacter ℂ N) :=
  OrderDual.ofDual (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H)

lemma mem_annDual {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annDual (N := N) H ↔ ∀ h ∈ H, χ (h : ZMod N) = 1 := by
  unfold annDual
  exact MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff

noncomputable def annFinset (H : Subgroup (ZMod N)ˣ) : Finset (DirichletCharacter ℂ N) := by
  classical
  exact (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
    (fun χ => ∀ h ∈ H, χ (h : ZMod N) = 1)

lemma mem_annFinset {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annFinset H ↔ χ ∈ annDual H := by
  classical
  simp [annFinset, mem_annDual]

lemma double_annDual {H : Subgroup (ZMod N)ˣ} {x : (ZMod N)ˣ} :
    (∀ χ ∈ annDual (N := N) H, χ (x : ZMod N) = 1) ↔ x ∈ H := by
  have h := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
      (M := ZMod N) (R := ℂ) (X := annDual (N := N) H) (m := x))
  rw [← h]
  congr 1
  have h' : OrderDual.toDual (annDual (N := N) H) =
      MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H := by
    simp [annDual]
  rw [h', OrderIso.symm_apply_apply]

lemma sum_annDual_mem (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∈ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = ((annFinset H).card : ℂ) := by
  classical
  have h1 : ∀ χ ∈ annFinset H, χ (x : ZMod N) = 1 := by
    intro χ hχ
    exact (mem_annDual.mp (mem_annFinset.mp hχ)) x hx
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma sum_annDual_not (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∉ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = 0 := by
  classical
  have hne : ∃ χ₀ ∈ annDual (N := N) H, χ₀ (x : ZMod N) ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact hx (double_annDual.mp hall)
  obtain ⟨χ₀, hχ₀, hval⟩ := hne
  set A := annFinset H with hAdef
  have hχ₀A : χ₀ ∈ A := mem_annFinset.mpr hχ₀
  have hsub : χ₀ (x : ZMod N) - 1 ≠ 0 := sub_ne_zero.mpr hval
  have himg : A.image (fun χ => χ₀ * χ) = A := by
    ext η
    constructor
    · intro hη
      rcases Finset.mem_image.mp hη with ⟨χ, hχ, rfl⟩
      exact mem_annFinset.mpr ((annDual H).mul_mem (mem_annFinset.mp hχ₀A) (mem_annFinset.mp hχ))
    · intro hη
      refine Finset.mem_image.mpr ⟨χ₀⁻¹ * η, ?_, ?_⟩
      · rw [mem_annFinset] at hη ⊢
        exact (annDual H).mul_mem ((annDual H).inv_mem hχ₀) hη
      · group
  have hinj : Function.Injective (fun χ : DirichletCharacter ℂ N => χ₀ * χ) := by
    intro a b hab
    exact mul_left_cancel hab
  have hmul : χ₀ (x : ZMod N) * (∑ χ ∈ A, χ (x : ZMod N)) =
      ∑ χ ∈ A, χ (x : ZMod N) := by
    rw [Finset.mul_sum]
    have h1 : (∑ χ ∈ A, χ₀ (x : ZMod N) * χ (x : ZMod N))
        = ∑ χ ∈ A, (χ₀ * χ) (x : ZMod N) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [MulChar.mul_apply]
    rw [h1]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have hfac : (χ₀ (x : ZMod N) - 1) * (∑ χ ∈ A, χ (x : ZMod N)) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left hsub

lemma char_mul_star {u v : (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ (u : ZMod N) * star (χ (v : ZMod N)) = χ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hs : star (χ (v : ZMod N)) = χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have h : χ (v : ZMod N) * χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul]
      congr 1
      simp
    exact inv_eq_of_mul_eq_one_right h
  rw [hs, ← map_mul]
  congr 1

lemma star_apply_unit (u : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have h : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul]
    congr 1
    simp
  exact inv_eq_of_mul_eq_one_right h

end FerrCoset



theorem Conjectures.Goldbach.LiurmtOddTwistTwoPoles :
    (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    η ≠ 1 →
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1)
    C η + (∑ χ ∈ E, star (A χ) * A (χ * η)) + star (A 1) * A η + star (A (η⁻¹)) * A 1 = d * D η
    ) := by
  classical
  intro N _ hN heven
  dsimp only
  intro η hηeven hηne
  set O : Finset (DirichletCharacter ℂ N) :=
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1) with hO
  set L : (ZMod N)ˣ → ℝ := fun a => ArithmeticFunction.vonMangoldt (a : ZMod N).val with hL
  set d : ℂ := (N.totient : ℂ) with hd
  set A : DirichletCharacter ℂ N → ℂ := fun χ =>
    ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N) with hA
  set Cc : DirichletCharacter ℂ N → ℂ := fun η =>
    ∑ χ ∈ O, star (A χ) * A (χ * η) with hCc
  set D : DirichletCharacter ℂ N → ℂ := fun η =>
    ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N) with hD
  set E : Finset (DirichletCharacter ℂ N) :=
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ => χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) with hE
  have hstarA : ∀ χ : DirichletCharacter ℂ N,
      star (A χ) = ∑ a : (ZMod N)ˣ, (L a : ℂ) * (χ⁻¹) (a : ZMod N) := by
    intro χ
    have hAχ : A χ = ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N) := by rw [hA]
    rw [hAχ]
    have hms : star (∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N))
        = ∑ a : (ZMod N)ˣ, star ((L a : ℂ) * χ (a : ZMod N)) := by
      simpa [Complex.star_def] using
        (map_sum (starRingEnd ℂ) (fun a : (ZMod N)ˣ => (L a : ℂ) * χ (a : ZMod N)) Finset.univ)
    rw [hms]
    apply Finset.sum_congr rfl
    intro a ha
    rw [star_mul]
    have hreal : star ((L a : ℂ)) = (L a : ℂ) := by simp [Complex.star_def]
    rw [MulChar.star_apply', hreal]
    ring
  have hAη : ∀ χ : DirichletCharacter ℂ N,
      A (χ * η) = ∑ b : (ZMod N)ˣ, (L b : ℂ) * χ (b : ZMod N) * η (b : ZMod N) := by
    intro χ
    rw [hA]
    apply Finset.sum_congr rfl
    intro b hb
    rw [MulChar.mul_apply]
    ring
  have hprod : ∀ χ : DirichletCharacter ℂ N,
      star (A χ) * A (χ * η) =
        ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
            ((χ⁻¹) (a : ZMod N) * χ (b : ZMod N)) := by
    intro χ
    rw [hstarA χ, hAη χ, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have hinnerχ : ∀ a b : (ZMod N)ˣ,
      (∑ χ : DirichletCharacter ℂ N,
          (χ⁻¹) (a : ZMod N) * χ (b : ZMod N))
        = if a = b then d else 0 := by
    intro a b
    have hterm : ∀ χ : DirichletCharacter ℂ N,
        (χ⁻¹) (a : ZMod N) * χ (b : ZMod N) = χ ((a⁻¹ * b : (ZMod N)ˣ) : ZMod N) := by
      intro χ
      have hinv : (χ⁻¹) (a : ZMod N) = χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) :=
        (MulChar.star_apply' χ (a : ZMod N)).symm.trans (FerrCoset.star_apply_unit a χ)
      rw [hinv, ← map_mul]
      congr 1
    simp_rw [hterm]
    rw [DirichletCharacter.sum_characters_eq ℂ (n := N) ((a⁻¹ * b : (ZMod N)ˣ) : ZMod N)]
    have hiff : (((a⁻¹ * b : (ZMod N)ˣ) : ZMod N) = 1) ↔ a = b := by
      constructor
      · intro h
        have hu : (a⁻¹ * b : (ZMod N)ˣ) = 1 := Units.ext (by simpa using h)
        have hh := congrArg (fun x : (ZMod N)ˣ => a * x) hu
        have hba : b = a := by simpa using hh
        exact hba.symm
      · intro hab
        subst hab
        simp
    by_cases h : a = b
    · subst h
      have hone : ((a⁻¹ * a : (ZMod N)ˣ) : ZMod N) = 1 := by simp
      simp [hone, hd]
    · have hne : ((a⁻¹ * b : (ZMod N)ˣ) : ZMod N) ≠ 1 := fun hq => h (hiff.mp hq)
      rw [if_neg hne, if_neg h]
  have hfull : (∑ χ : DirichletCharacter ℂ N, star (A χ) * A (χ * η)) = d * D η := by
    have step1 : (∑ χ : DirichletCharacter ℂ N, star (A χ) * A (χ * η))
        = ∑ χ : DirichletCharacter ℂ N, ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
            (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
              ((χ⁻¹) (a : ZMod N) * χ (b : ZMod N)) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      exact hprod χ
    rw [step1]
    have step2 : (∑ χ : DirichletCharacter ℂ N, ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
            (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
              ((χ⁻¹) (a : ZMod N) * χ (b : ZMod N)))
        = ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ, ∑ χ : DirichletCharacter ℂ N,
            (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
              ((χ⁻¹) (a : ZMod N) * χ (b : ZMod N)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    rw [step2]
    have step3 : ∀ a b : (ZMod N)ˣ,
        (∑ χ : DirichletCharacter ℂ N,
            (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
              ((χ⁻¹) (a : ZMod N) * χ (b : ZMod N)))
          = (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) *
              (if a = b then d else 0) := by
      intro a b
      rw [← Finset.mul_sum, hinnerχ a b]
    simp_rw [step3]
    have step4 : (∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          (L a : ℂ) * (L b : ℂ) * η (b : ZMod N) * (if a = b then d else 0))
        = d * ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
        ring
      · intro b hb hba
        have hne : ¬ (a = b) := fun h => hba h.symm
        rw [if_neg hne, mul_zero]
      · intro hnot
        exact absurd ha hnot
    rw [step4]
  have h1even : (1 : DirichletCharacter ℂ N) (-1) = 1 := by
    have h := MulChar.one_apply_coe (R := ZMod N) (R' := ℂ) (-1 : (ZMod N)ˣ)
    simpa using h
  have hetaeven : (η⁻¹) (-1) = 1 := by
    rw [MulChar.inv_apply_eq_inv', hηeven]
    simp
  have h1ne : (1 : DirichletCharacter ℂ N) ≠ η⁻¹ := by
    intro h
    apply hηne
    have hc := congrArg (fun z : DirichletCharacter ℂ N => z⁻¹) h
    have h1 : (1 : DirichletCharacter ℂ N) = η := by simpa using hc
    exact h1.symm
  let F : DirichletCharacter ℂ N → ℂ := fun χ => star (A χ) * A (χ * η)
  have hF1 : F 1 = star (A 1) * A η := by
    dsimp only [F]
    rw [one_mul]
  have hFinv : F (η⁻¹) = star (A (η⁻¹)) * A 1 := by
    dsimp only [F]
    rw [inv_mul_cancel]
  have hpoint : ∀ χ : DirichletCharacter ℂ N,
      (if χ (-1) = -1 then F χ else 0) +
        (if (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) then F χ else 0) +
        (if χ = 1 then F 1 else 0) +
        (if χ = η⁻¹ then F (η⁻¹) else 0) = F χ := by
    intro χ
    by_cases hodd : χ (-1) = -1
    · have hne1 : χ ≠ 1 := by
        intro h
        rw [h] at hodd
        rw [h1even] at hodd
        norm_num at hodd
      have hnev : χ ≠ η⁻¹ := by
        intro h
        rw [h, hetaeven] at hodd
        norm_num at hodd
      have hE : ¬ (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) := by
        intro h
        rw [h.1] at hodd
        norm_num at hodd
      rw [if_pos hodd, if_neg hE, if_neg hne1, if_neg hnev]
      ring
    · rcases χ.even_or_odd with hev | ho
      · have hev' : χ (-1) = 1 := hev
        by_cases h1 : χ = 1
        · have hE : ¬ (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) := by
            intro h; exact h.2.1 h1
          have hnev : χ ≠ η⁻¹ := by rw [h1]; exact h1ne
          rw [if_neg hodd, if_neg hE, if_pos h1, if_neg hnev]
          rw [h1]
          simp
        · by_cases h2 : χ = η⁻¹
          · have hE : ¬ (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) := by
              intro h
              have hχη : χ * η = 1 := by rw [h2, inv_mul_cancel]
              exact h.2.2 hχη
            rw [if_neg hodd, if_neg hE, if_neg h1, if_pos h2]
            rw [h2]
            simp
          · have hηne1 : χ * η ≠ 1 := by
              intro hc
              have hinv := inv_eq_of_mul_eq_one_right hc
              have hh := congrArg (fun z : DirichletCharacter ℂ N => z⁻¹) hinv
              exact h2 (by simpa using hh)
            have hE : (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) := ⟨hev', h1, hηne1⟩
            rw [if_neg hodd, if_pos hE, if_neg h1, if_neg h2]
            ring
      · exact absurd ho hodd
  have hsum_point : (∑ χ : DirichletCharacter ℂ N, F χ)
      = (∑ χ ∈ O, F χ) + (∑ χ ∈ E, F χ) + F 1 + F (η⁻¹) := by
    have hOsum : (∑ χ ∈ O, F χ) = ∑ χ : DirichletCharacter ℂ N,
        if χ (-1) = -1 then F χ else 0 := by
      rw [hO, Finset.sum_filter]
    have hEsum : (∑ χ ∈ E, F χ) = ∑ χ : DirichletCharacter ℂ N,
        if (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) then F χ else 0 := by
      rw [hE, Finset.sum_filter]
    have hdelta1 : (∑ χ : DirichletCharacter ℂ N, if χ = 1 then F 1 else 0) = F 1 := by
      rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ N) (fun _ => F 1)]
      simp
    have hdelta2 : (∑ χ : DirichletCharacter ℂ N, if χ = η⁻¹ then F (η⁻¹) else 0) = F (η⁻¹) := by
      rw [Finset.sum_ite_eq' Finset.univ (η⁻¹) (fun _ => F (η⁻¹))]
      simp
    calc (∑ χ : DirichletCharacter ℂ N, F χ)
        = ∑ χ : DirichletCharacter ℂ N,
            ((if χ (-1) = -1 then F χ else 0) +
              (if (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) then F χ else 0) +
              (if χ = 1 then F 1 else 0) +
              (if χ = η⁻¹ then F (η⁻¹) else 0)) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          exact (hpoint χ).symm
      _ = (∑ χ : DirichletCharacter ℂ N, if χ (-1) = -1 then F χ else 0) +
            (∑ χ : DirichletCharacter ℂ N, if (χ (-1) = 1 ∧ χ ≠ 1 ∧ χ * η ≠ 1) then F χ else 0) +
            (∑ χ : DirichletCharacter ℂ N, if χ = 1 then F 1 else 0) +
            (∑ χ : DirichletCharacter ℂ N, if χ = η⁻¹ then F (η⁻¹) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ χ ∈ O, F χ) + (∑ χ ∈ E, F χ) + F 1 + F (η⁻¹) := by
          rw [hOsum, hEsum, hdelta1, hdelta2]
  have hLHS : Cc η + (∑ χ ∈ E, star (A χ) * A (χ * η)) +
      star (A 1) * A η + star (A (η⁻¹)) * A 1
      = ∑ χ : DirichletCharacter ℂ N, F χ := by
    have hCc : Cc η = ∑ χ ∈ O, F χ := by rw [hCc]
    rw [hCc, ← hF1, ← hFinv]
    exact hsum_point.symm
  rw [hLHS, hfull]
