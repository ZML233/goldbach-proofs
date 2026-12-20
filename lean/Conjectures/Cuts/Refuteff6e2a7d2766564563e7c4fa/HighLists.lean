import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.BoundedDifferences
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ResidueCount

/-!
An elementary incidence bound for one or two natural centers in an
arithmetic progression. It supplies the conditional late-stage list
estimates without a primality or independence assumption on the list.
-/

namespace GN06.Translate.Bounded
open Finset GN06.Segments GN06.Translate.Bounds GN06.Translate.Supply
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {F : ℕ → Finset ℕ} {c : ℕ → ℝ}
  {d t : ℝ} {r k j b g M : ℕ} {α ι : Type*}

section
variable {p N x y : ℕ} {a b₀ : ℤ} {rev : Bool}

def InLine (M N : ℕ) (a : ℤ) (x : ℕ) : Prop :=
  ∃ t ∈ Icc (0:ℤ) ((N:ℤ)-1), (x:ℤ) = a + (M:ℤ)*t

def line (M N : ℕ) (a : ℤ) :=
  (Icc (0:ℤ) ((N:ℤ)-1)).image (fun t => (a+(M:ℤ)*t).toNat)

theorem InLine.mem (h : InLine M N a x) : x ∈ line M N a := by
  obtain ⟨t,ht,he⟩ := h
  exact mem_image.mpr ⟨t,ht,by rw [← he,Int.toNat_natCast]⟩

theorem line_card (M N : ℕ) (a : ℤ) : (line M N a).card ≤ N := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

def offsets (rev : Bool) (x : ℕ) : Finset ℤ :=
  {orient rev ((x:ℤ)-1), orient rev ((x:ℤ)+1)}

def hits (p M N y : ℕ) (a δ : ℤ) (rev : Bool) :=
  ((Icc (0:ℤ) ((N:ℤ)-1)).filter fun t =>
    (p:ℤ) ∣ (orient rev y + a + δ) + (M:ℤ)*t).image (fun t => (a+(M:ℤ)*t).toNat)

def hitEither (p M N y : ℕ) (a : ℤ) (rev : Bool) :=
  hits p M N y a (-1) rev ∪ hits p M N y a 1 rev

theorem hits_card (hp : p.Prime) (hm : ¬ p ∣ M) (hN : p ≤ N)
    (y : ℕ) (a δ : ℤ) (rev : Bool) :
    (hits p M N y a δ rev).card * p ≤ 2*N :=
  (Nat.mul_le_mul_right _ card_image_le).trans (ResidueMask.affine_size hp hm hN _)

theorem hitEither_card (hp : p.Prime) (hm : ¬ p ∣ M) (hN : p ≤ N)
    (y : ℕ) (a : ℤ) (rev : Bool) :
    (hitEither p M N y a rev).card * p ≤ 4*N := by
  apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
  rw [Nat.add_mul]
  exact (Nat.add_le_add (hits_card hp hm hN y a _ rev)
    (hits_card hp hm hN y a _ rev)).trans (by omega)

theorem InLine.hit (h : InLine M N a x) {δ : ℤ}
    (hd : (p:ℤ) ∣ (y:ℤ) + orient rev ((x:ℤ)+δ)) :
    x ∈ hits p M N y a δ rev := by
  obtain ⟨t,ht,he⟩ := h
  refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,by rw [← he,Int.toNat_natCast]⟩
  cases rev
  · unfold orient at hd ⊢
    simp only [Bool.false_eq_true,ite_false] at hd ⊢
    rw [he] at hd
    convert hd using 1
    ring
  · unfold orient at hd ⊢
    simp only [ite_true] at hd ⊢
    rw [he] at hd
    convert Int.dvd_neg.mpr hd using 1
    ring

theorem reject_dvd {T : Finset ℤ} (hp : p.Prime) (hy : y < p)
    (h : y ∈ banned T p) : ∃ t ∈ T, (p:ℤ) ∣ (y:ℤ)+t := by
  by_contra! hn
  have hb := (banned_iff hp).mpr hn
  rw [residue,Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hy),Int.toNat_natCast] at hb
  exact hb h

theorem InLine.hitEither (h : InLine M N a x) {t : ℤ} (ht : t ∈ offsets rev x)
    (hd : (p:ℤ) ∣ (y:ℤ)+t) :
    x ∈ hitEither p M N y a rev := by
  rcases mem_insert.mp ht with he | he
  · rw [he,sub_eq_add_neg] at hd
    exact mem_union_left _ (h.hit hd)
  · rw [mem_singleton.mp he] at hd
    exact mem_union_right _ (h.hit hd)
end

section
variable {p N y : ℕ} {a b₀ : ℤ} {rev : Bool}

/-- A list of actual natural centers in an arithmetic progression.
The two state displacements are computed in the integers. -/
structure OneLine (A : Pool ℕ) (M N : ℕ) (a : ℤ) (rev : Bool) : Prop where
  inside : ∀ x ∈ A.items, InLine M N a x
  marks : ∀ x ∈ A.items, A.marks x ⊆ offsets rev x

structure TwoLines (A : Pool (ℕ × ℕ)) (M N : ℕ) (a b₀ : ℤ) (rev : Bool) : Prop where
  first : ∀ x ∈ A.items, InLine M N a x.1
  second : ∀ x ∈ A.items, InLine M N b₀ x.2
  marks : ∀ x ∈ A.items, A.marks x ⊆ offsets rev x.1 ∪ offsets rev x.2

theorem OneLine.count {A : Pool ℕ} (h : OneLine A M N a rev)
    (hp : p.Prime) (hm : ¬ p ∣ M) (hN : p ≤ N) (hy : y < p) :
    (A.reject p y).card * p ≤ 4*N := by
  apply le_trans _ (hitEither_card hp hm hN y a rev)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨t,ht,hd⟩ := reject_dvd hp hy hm
  exact (h.inside x hx).hitEither (h.marks x hx ht) hd

theorem TwoLines.count {A : Pool (ℕ × ℕ)} (h : TwoLines A M N a b₀ rev)
    (hp : p.Prime) (hm : ¬ p ∣ M) (hN : p ≤ N) (hy : y < p) :
    (A.reject p y).card * p ≤ 8*(N*N) := by
  have hs : A.reject p y ⊆ (hitEither p M N y a rev ×ˢ line M N b₀) ∪
      (line M N a ×ˢ hitEither p M N y b₀ rev) := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    obtain ⟨t,ht,hd⟩ := reject_dvd hp hy ht
    rcases mem_union.mp (h.marks x hx ht) with h₁ | h₂
    · exact mem_union_left _ (mem_product.mpr
        ⟨(h.first x hx).hitEither h₁ hd, (h.second x hx).mem⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨(h.first x hx).mem,(h.second x hx).hitEither h₂ hd⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le ..))).trans
  rw [card_product,card_product,Nat.add_mul,Nat.mul_right_comm _ _ p,
    Nat.mul_assoc (line M N a).card]
  exact (Nat.add_le_add
    (Nat.mul_le_mul (hitEither_card hp hm hN y a rev) (line_card ..))
    (Nat.mul_le_mul (line_card ..) (hitEither_card hp hm hN y b₀ rev))).trans_eq (by ring)
end

section
variable {N : ℕ} {a b₀ : ℤ} {rev : Bool} {R : Finset ℤ} {G : Finset ℕ}

/-- Even a loss of 90j bits in the initial count leaves enough
concentration to screen the high primes simultaneously. -/
theorem Pool.Size.from_box {A : Pool α} {V : ℕ}
    (hp : ∀ p ∈ G, 0 < p) (hj : 1 ≤ j) (hv : 0 < V)
    (ha : V ≤ 2^(90*j)*A.items.card)
    (hc : ∀ p ∈ G, ∀ y ∈ F p, (A.reject p y).card * p ≤ 8*V) :
    A.Size G F j (2^(200*j)) (A.target j) := by
  have hn : A.items.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hv.trans_le ha))
  apply Pool.Size.high hp hn hj
  intro p h y hy
  have h8 : 8*2^(90*j) ≤ 2^(100*j) := by
    rw [show 8 = 2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := (hc p h y hy).trans (Nat.mul_le_mul_left _ ha)
  rw [← Nat.mul_assoc] at hu
  exact_mod_cast hu.trans (Nat.mul_le_mul_right _ h8)

theorem OneLine.high {A : Pool ℕ} (h : OneLine A M N a rev)
    (hj : 1 ≤ j) (hn : 0 < N) (hN : cut b (advance j) ≤ N)
    (ha : N ≤ 2^(90*j)*A.items.card) (R : Finset ℤ) :
    A.Size (late (tested b j M) j) (permits R) j (2^(200*j)) (A.target j) := by
  apply Pool.Size.from_box _ hj hn ha
  · intro p hp y hy
    obtain ⟨hpr,hc,hm⟩ := mem_tested.mp (mem_sdiff.mp hp).1
    have hy' := mem_range.mp (mem_sdiff.mp hy).1
    exact (h.count hpr hm (hc.trans hN) hy').trans (by omega)
  · intro p hp
    exact (mem_tested.mp (mem_sdiff.mp hp).1).1.pos

theorem TwoLines.high {A : Pool (ℕ × ℕ)} (h : TwoLines A M N a b₀ rev)
    (hj : 1 ≤ j) (hn : 0 < N) (hN : cut b (advance j) ≤ N)
    (ha : N*N ≤ 2^(90*j)*A.items.card) (R : Finset ℤ) :
    A.Size (late (tested b j M) j) (permits R) j (2^(200*j)) (A.target j) := by
  apply Pool.Size.from_box _ hj (Nat.mul_pos hn hn) ha
  · intro p hp y hy
    obtain ⟨hpr,hc,hm⟩ := mem_tested.mp (mem_sdiff.mp hp).1
    exact h.count hpr hm (hc.trans hN) (mem_range.mp (mem_sdiff.mp hy).1)
  · intro p hp
    exact (mem_tested.mp (mem_sdiff.mp hp).1).1.pos
end

section
variable {G : Finset ℕ} {a b₀ : ℤ} {N x : ℕ} {rev : Bool}
  {V : Finset ℕ} {Z : Finset (ℕ × ℕ)} {value : ℕ → ℕ}

theorem offsets_card (rev : Bool) (x : ℕ) : (offsets rev x).card ≤ 2 :=
  (card_insert_le ..).trans (by rw [card_singleton])

def centers (V : Finset ℕ) (rev : Bool) : Pool ℕ :=
  ⟨V,offsets rev,fun x _ => (offsets_card rev x).trans (by decide)⟩

def duos (Z : Finset (ℕ × ℕ)) (rev : Bool) : Pool (ℕ × ℕ) :=
  ⟨Z,fun x => offsets rev x.1 ∪ offsets rev x.2,
    fun x _ => (card_union_le ..).trans (Nat.add_le_add (offsets_card rev x.1) (offsets_card rev x.2))⟩

theorem centers_line (h : ∀ x ∈ V, InLine M N a x) (rev : Bool) :
    OneLine (centers V rev) M N a rev := ⟨h,fun _ _ => Subset.refl _⟩

theorem duos_lines (h : ∀ x ∈ Z, InLine M N a x.1 ∧ InLine M N b₀ x.2)
    (rev : Bool) : TwoLines (duos Z rev) M N a b₀ rev :=
  ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2,fun _ _ => Subset.refl _⟩

theorem offsets_pair {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    offsets false u ∪ offsets false v = (pair u v).image (fun t : ℕ => (t:ℤ)) := by
  ext t
  simp only [offsets,orient,Bool.false_eq_true,ite_false,mem_union,mem_insert,mem_singleton,
    pair,image_insert,image_singleton,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub hu,Nat.cast_sub hv]
  tauto

theorem kept_pair {T : Pool α} {w : α} {u v : ℕ}
    (hp : ∀ p ∈ G, p.Prime) (hy : ∀ p ∈ G, value p < p)
    (hu : 0 < u) (hv : 0 < v)
    (ht : T.marks w = offsets false u ∪ offsets false v) :
    w ∈ T.kept G value ↔
      w ∈ T.items ∧ ∀ p ∈ G, ∀ t ∈ pair u v, ¬ p ∣ value p+t := by
  rw [Pool.mem_kept hp hy,ht,offsets_pair hu hv]
  apply and_congr_right
  intro _
  constructor
  · intro h p h' t hₜ
    rw [← Int.natCast_dvd_natCast,Int.natCast_add]
    exact h p h' _ (mem_image_of_mem _ hₜ)
  · intro h p h' t hₜ
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hₜ
    rw [← Int.natCast_add,Int.natCast_dvd_natCast]
    exact h p h' i hi

theorem centers_kept (hp : ∀ p ∈ G, p.Prime) (hy : ∀ p ∈ G, value p < p)
    (hx : 0 < x) :
    x ∈ (centers V false).kept G value ↔
      x ∈ V ∧ ∀ p ∈ G, ∀ t ∈ pair x x, ¬ p ∣ value p+t :=
  kept_pair hp hy hx hx (by simp [centers])

theorem duos_kept {w : ℕ × ℕ} (hp : ∀ p ∈ G, p.Prime) (hy : ∀ p ∈ G, value p < p)
    (hx : 0 < w.1) (hy' : 0 < w.2) :
    w ∈ (duos Z false).kept G value ↔
      w ∈ Z ∧ ∀ p ∈ G, ∀ t ∈ pair w.1 w.2, ¬ p ∣ value p+t :=
  kept_pair hp hy hx hy' rfl
end

end
end GN06.Translate.Bounded
