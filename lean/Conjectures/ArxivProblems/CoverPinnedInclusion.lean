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

open Finset in
theorem Conjectures.ArxivProblems.CoverPinnedInclusion : (∀ (G : Type) [Fintype G] [DecidableEq G] [AddCommGroup G],
(∀ a : G, a + a = 0) → ∀ d : ℕ, Odd (d+2) → ∀ s v : G,
let A := ((Finset.univ : Finset G).powersetCard (d+2)).filter
  (fun X => (∑ x ∈ X, x) = s)
(A.filter (v ∈ ·)).card * (Fintype.card G - (d+1)) ≤ A.card * (d+2)) := by
  intro G _ _ _ h2 d hm s v A
  let B := A.filter (v ∈ ·)
  let F := B.sigma fun X => X.erase v
  let n := Fintype.card G - 1
  have he : n+1 = Fintype.card G := Nat.sub_add_cancel (Fintype.card_pos)
  have size (X) (hX : X ∈ B) : (X.erase v).card = d+1 := by
    obtain ⟨h,hv⟩ := mem_filter.mp hX
    rw [card_erase_of_mem hv,(mem_powersetCard.mp (mem_filter.mp h).1).2]
    omega
  let drop : (Σ _ : Finset G, G) → Finset G := fun p => (p.1.erase v).erase p.2
  have rep {X : Finset G} {x : G} (h : (⟨X,x⟩ : Σ _ : Finset G, G) ∈ F) :
      (∑ y ∈ drop ⟨X,x⟩, y) + x + v = s ∧
      insert v (insert x (drop ⟨X,x⟩)) = X := by
    obtain ⟨hX,hx⟩ := mem_sigma.mp h
    obtain ⟨hX,hv⟩ := mem_filter.mp hX
    change x ∈ X.erase v at hx
    change v ∈ X at hv
    simp only [drop]
    rw [insert_erase hx,insert_erase hv,sum_erase_add _ _ hx,sum_erase_add _ _ hv]
    exact ⟨(mem_filter.mp hX).2,rfl⟩
  have inj : Set.InjOn drop F := by
    rintro ⟨X,x⟩ hx ⟨Y,y⟩ hy e
    obtain ⟨a,b⟩ := rep hx
    obtain ⟨a',b'⟩ := rep hy
    rw [e] at a b
    have hxy : x = y := add_left_cancel (add_right_cancel (a.trans a'.symm))
    rw [hxy] at b
    rw [b.symm.trans b',hxy]
  have hle : F.card ≤ (powersetCard d ((univ : Finset G).erase v)).card := by
    apply card_le_card_of_injOn drop _ inj
    rintro ⟨X,x⟩ h
    obtain ⟨hX,hx⟩ := mem_sigma.mp h
    change x ∈ X.erase v at hx
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hy).2).1,mem_univ _⟩
    · change ((X.erase v).erase x).card = _
      rw [card_erase_of_mem hx,size X hX]; omega
  unfold F at hle
  rw [card_sigma,sum_congr rfl size,sum_const,smul_eq_mul,
    card_powersetCard,card_erase_of_mem (mem_univ v),card_univ] at hle
  have eq : A.card * Fintype.card G = (Fintype.card G).choose (d+2) :=
    odd_projection G G (AddMonoidHom.id G) Function.surjective_id h2 _ hm s
  have ht : A.card * (d+2) = n.choose (d+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
    rw [Nat.add_one_mul_choose_eq,he,← mul_assoc,mul_comm _ A.card,eq]
  rw [ht,← he,show n+1-(d+1) = n-d by omega]
  apply (Nat.mul_le_mul_right_iff (show 0 < d+1 by omega)).mp
  rw [Nat.choose_succ_right_eq,mul_right_comm]
  exact Nat.mul_le_mul_right _ hle
