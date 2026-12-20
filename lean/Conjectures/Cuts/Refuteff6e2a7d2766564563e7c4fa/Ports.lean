import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ColumnCRT

/-!
The two prime progressions at a fixed boundary of a column.
The first member of a right-hand pair uses the negative neighbor,
so that the second label minus the first is B₁ - B₂ - 2.
-/

namespace GN06.ColumnCRT

open Finset Segments ReuseRows

variable {S : Segment} {b j t M : ℕ} {ρ : ℤ} {C : ℕ → ℤ}

def leftPort (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) (t : ℕ) : ℤ × ℤ :=
  let u := C t - (ρ + exits S t)
  (u,u)

def rightPort (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) (t : ℕ) : ℤ × ℤ :=
  (ρ + entries S t - (C t - 1), ρ + entries S t - (C t + 1))

def ports (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) : Finset (ℤ × ℤ) :=
  (range 4).image (leftPort S ρ C) ∪ (range 4).image (rightPort S ρ C)

theorem ports_card (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) :
    (ports S ρ C).card ≤ 8 := by
  unfold ports
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by rw [card_range]))

theorem left_mem (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) (ht : t < 4) :
    leftPort S ρ C t ∈ ports S ρ C :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr ht))

theorem right_mem (S : Segment) (ρ : ℤ) (C : ℕ → ℤ) (ht : t < 4) :
    rightPort S ρ C t ∈ ports S ρ C :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ht))

private theorem port_unit {z : ℤ} (hs : S.Fits b j) (hz : 5 ≤ cut b j)
    (h : ∀ q ∈ S.used (cut b j), ¬(q:ℤ) ∣ z) :
    z.natAbs.Coprime (baseModulus S b j) := by
  apply Nat.coprime_of_dvd
  intro q hq hd hm
  exact h q ((used_iff hs hz hq).mp hm) (Int.natCast_dvd.mpr hd)

theorem Classes.ports_unit (h : Classes S b j ρ C) (hs : S.Fits b j) (hz : 5 ≤ cut b j) :
    ∀ i ∈ ports S ρ C, i.1.natAbs.Coprime (baseModulus S b j) ∧
      i.2.natAbs.Coprime (baseModulus S b j) := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    have hu := port_unit hs hz (fun q hq => (h.good t q hq).first)
    exact ⟨hu,hu⟩
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    simp only [rightPort, sub_eq_add_neg (C t) 1]
    exact ⟨port_unit hs hz (fun q hq => (h.good t q hq).last (-1) (Or.inr rfl)),
      port_unit hs hz (fun q hq => (h.good t q hq).last 1 (Or.inl rfl))⟩

variable {A₁ A₂ B₁ B₂ p : ℤ}

theorem left_dvd (S : Segment) (C : ℕ → ℤ) (t : ℕ)
    (h₁ : A₁ ≡ ρ [ZMOD (M:ℤ)]) (h₂ : A₂ ≡ ρ [ZMOD (M:ℤ)]) :
    (M:ℤ) ∣ A₁ - A₂ + (leftPort S ρ C t).1 - (leftPort S ρ C t).2 := by
  convert Int.modEq_iff_dvd.mp (h₂.trans h₁.symm) using 1
  dsimp only [leftPort]
  omega

theorem right_dvd (S : Segment) (C : ℕ → ℤ) (t : ℕ)
    (h₁ : B₁ ≡ ρ [ZMOD (M:ℤ)]) (h₂ : B₂ ≡ ρ [ZMOD (M:ℤ)]) :
    (M:ℤ) ∣ B₁ - B₂ - 2 + (rightPort S ρ C t).1 - (rightPort S ρ C t).2 := by
  convert Int.modEq_iff_dvd.mp (h₂.trans h₁.symm) using 1
  dsimp only [rightPort]
  omega

/-- Solving for a center from the first incoming label. -/
def leftCenter (S : Segment) (t : ℕ) (A₁ p : ℤ) := p + (A₁ + exits S t)

/-- Solving for a center from the second copy's outgoing label. -/
def rightCenter (S : Segment) (t : ℕ) (B₂ p : ℤ) := B₂ + entries S t + 1 - p

theorem left_center (A₂ : ℤ) (h₁ : A₁ ≡ ρ [ZMOD (M:ℤ)])
    (hp : (M:ℤ) ∣ p - (leftPort S ρ C t).1) :
    let w := leftCenter S t A₁ p
    w ≡ C t [ZMOD (M:ℤ)] ∧ w - (A₁ + exits S t) = p ∧
      w - (A₂ + exits S t) = p + (A₁-A₂) := by
  have he : p ≡ (leftPort S ρ C t).1 [ZMOD (M:ℤ)] := (Int.modEq_iff_dvd.mpr hp).symm
  dsimp only [leftPort] at he
  dsimp only [leftCenter]
  refine ⟨?_,by omega,by omega⟩
  simpa only [sub_add_cancel] using he.add (h₁.add_right (exits S t))

theorem right_center (B₁ : ℤ) (h₂ : B₂ ≡ ρ [ZMOD (M:ℤ)])
    (hp : (M:ℤ) ∣ p - (rightPort S ρ C t).1) :
    let w := rightCenter S t B₂ p
    w ≡ C t [ZMOD (M:ℤ)] ∧ B₂ + entries S t - (w-1) = p ∧
      B₁ + entries S t - (w+1) = p + (B₁-B₂-2) := by
  have he : p ≡ (rightPort S ρ C t).1 [ZMOD (M:ℤ)] := (Int.modEq_iff_dvd.mpr hp).symm
  dsimp only [rightPort] at he
  dsimp only [rightCenter]
  refine ⟨?_,by omega,by omega⟩
  convert ((h₂.add_right (entries S t)).add_right 1).sub he using 1
  omega

theorem leftCenter_injective (S : Segment) (t : ℕ) (A₁ : ℤ) :
    Function.Injective (leftCenter S t A₁) := by
  intro p q he
  exact add_right_cancel he

theorem rightCenter_injective (S : Segment) (t : ℕ) (B₂ : ℤ) :
    Function.Injective (rightCenter S t B₂) := by
  intro p q he
  exact sub_right_inj.mp he

end GN06.ColumnCRT
