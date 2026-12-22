import Mathlib

open Finset in
-- Translation lemma from my CoverOddProjection argument.
private theorem odd_projection : (∀ (G : Type) [Fintype G] [DecidableEq G] [AddCommGroup G],
∀ (H : Type) [Fintype H] [DecidableEq H] [AddCommGroup H],
∀ f : G →+ H, Function.Surjective f → (∀ a : H, a + a = 0) →
∀ m : ℕ, Odd m → ∀ s : H,
let A := (Finset.univ : Finset G).powersetCard m
(A.filter (fun X => (∑ x ∈ X, f x) = s)).card * Fintype.card H =
  (Fintype.card G).choose m) := by
  intro G _ _ _ H _ _ _ f hf h2 m hm s A
  let B := fun t => A.filter fun X => ∑ x ∈ X, f x = t
  let tr := fun (a : G) (X : Finset G) => X.image (· + a)
  have step (a : G) {X t} (h : X ∈ B t) : tr a X ∈ B (t+f a) := by
    obtain ⟨hX,e⟩ := mem_filter.mp h
    have hx := (mem_powersetCard.mp hX).2
    have inj : Function.Injective (fun x : G => x+a) := add_left_injective a
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · exact (card_image_of_injective X inj).trans hx
    unfold tr
    rw [sum_image inj.injOn]
    simp only [map_add,sum_add_distrib,sum_const,e,hx]
    obtain ⟨k,hk⟩ := hm
    rw [hk,add_smul,mul_comm 2,mul_smul,two_smul,h2,smul_zero,zero_add,one_smul]
  have inv (a : G) (X) : tr (-a) (tr a X) = X := by
    unfold tr
    rw [image_image]
    simp
  have eq (t : H) : (B t).card = (B s).card := by
    obtain ⟨a,ha⟩ := hf (s-t)
    refine card_bij' (fun X _ => tr a X) (fun X _ => tr (-a) X) ?_ ?_ (fun X _ => inv a X) ?_
    · intro X h
      simpa [ha,add_comm] using step a h
    · intro X h
      simpa [ha,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using step (-a) h
    · intro X _
      simpa using inv (-a) X
  have h : A.card = ∑ t, (B t).card := card_eq_sum_card_fiberwise
    (f:=fun X => ∑ x ∈ X, f x) (fun _ _ => mem_univ _)
  simp_rw [eq] at h
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at h
  unfold A at h
  rw [card_powersetCard,card_univ] at h
  exact h.symm

theorem Conjectures.ArxivProblems.CoverCrossOutputs : (∀ (G : Type) [Fintype G] [DecidableEq G] [AddCommGroup G],
∀ (H : Type) [Fintype H] [DecidableEq H] [AddCommGroup H],
∀ k t m : ℕ, t ≤ k → Odd m → (∀ a : H, a + a = 0) →
∀ π : G →+ (Fin t → H), Function.Surjective π →
let M := Fintype.card G
let InPart := ↥((Finset.univ : Finset G).powersetCard (m+1))
∀ target : (Fin t → InPart) → Fin (k-t) → Fin t → H,
let Y := Σ X : Fin t → InPart, (j : Fin (k-t)) →
  ↥(((Finset.univ : Finset G).powersetCard m).filter
    (fun A => (∑ x ∈ A, π x) = -target X j))
Fintype.card Y * (m+1)^t * Fintype.card H ^ (t*(k-t)) =
  (M.choose m)^k * (M-m)^t) := by
  intro G _ _ _ H _ _ _ k t m ht hm h2 π hπ M InPart target Y
  let C := fun X j => ((Finset.univ : Finset G).powersetCard m).filter
    (fun A => ∑ x ∈ A, π x = -target X j)
  have hi : Fintype.card InPart = M.choose (m+1) := by
    simp [InPart,M,Finset.card_powersetCard]
  have hx (X) (j) : Fintype.card ↥(C X j) * Fintype.card H ^ t = M.choose m := by
    have h := odd_projection G (Fin t → H) π hπ (fun a => funext fun i => h2 (a i))
      m hm (-target X j)
    rw [Fintype.card_fun,Fintype.card_fin] at h
    exact (congrArg (· * Fintype.card H ^ t) (Fintype.card_coe _)).trans h
  have hc : Fintype.card Y * Fintype.card H ^ (t*(k-t)) =
      (M.choose (m+1))^t * (M.choose m)^(k-t) := by
    change Fintype.card (Σ X : Fin t → InPart, (j : Fin (k-t)) → ↥(C X j)) * _ = _
    rw [Fintype.card_sigma,Finset.sum_mul,pow_mul]
    have term (X : Fin t → InPart) :
        Fintype.card ((j : Fin (k-t)) → ↥(C X j)) * (Fintype.card H^t)^(k-t) =
          (M.choose m)^(k-t) := by
      simpa only [Fintype.card_pi,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin] using
        Finset.prod_congr (rfl : (Finset.univ : Finset (Fin (k-t))) = _) (fun j _ => hx X j)
    simp_rw [term]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,hi,smul_eq_mul]
  rw [mul_right_comm,hc,mul_right_comm,← mul_pow,Nat.choose_succ_right_eq,mul_pow]
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le ht]
