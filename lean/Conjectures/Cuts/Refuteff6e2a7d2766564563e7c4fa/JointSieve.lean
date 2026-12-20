import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointCounting
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LowFamily

/-! The ordinary free pair can satisfy both fixed neighbors.
Two background offsets and six slot offsets per coordinate fit
inside the same one-variable sieve. Count all slots together. -/

namespace GN06.JointSieve

open GN06.EdgeCorrelation GN06.ResidueMask Finset
noncomputable section
open scoped Classical

variable {P : Finset ℕ} {N M L : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem avoid (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (hs : LineBound P N L)
    (Z : ℕ → Finset ℤ) (hz : ∀ p ∈ P, (Z p).card ≤ 9) :
    ∃ A ⊆ range N, N ≤ L*A.card ∧
      ∀ x ∈ A, ∀ p ∈ P, ∀ z ∈ Z p, ¬ (p:ℤ) ∣ z + (M:ℤ)*x := by
  have H : ∀ p : ℕ, ∀ z : ℤ, ∃ r : ℕ, p ∈ P →
      r < p ∧ ∀ x : ℤ, (p:ℤ) ∣ z+(M:ℤ)*x → (p:ℤ) ∣ x-r := by
    intro p z
    by_cases h : p ∈ P
    · obtain ⟨r,hr⟩ := cover (hp _ h).1 (hp _ h).2 z
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose r hr using H
  let B := fun p => (Z p).image (r p)
  have hb (p) (h : p ∈ P) : B p ⊆ range p ∧ (B p).card ≤ 9 := by
    refine ⟨?_,card_image_le.trans (hz p h)⟩
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hr p z h).1
  refine ⟨_,filter_subset _ _,hs B hb,?_⟩
  intro x hx p h z hmem hd
  have he : r p z ≡ x [MOD p] := Nat.modEq_iff_dvd.mpr ((hr p z h).2 _ hd)
  apply (mem_filter.mp hx).2 p h
  change r p z % p = x % p at he
  have hxr : x % p = r p z := he.symm.trans (Nat.mod_eq_of_lt (hr p z h).1)
  rw [hxr]
  exact mem_image_of_mem _ hmem

structure Plan (ι : Type) where
  common : Bool → ℕ → Finset ℤ
  active : Bool → Finset ι
  shift : Bool → ι → ℤ → ℤ
  two : ∀ i p, (common i p).card ≤ 2
  six : ∀ i, (active i).card ≤ 6

namespace Plan
variable {J : Plan ι}

def coord (d : ℕ × ℕ) (i : Bool) := if i then d.1 else d.2

def background (J : Plan ι) (P : Finset ℕ) (M : ℕ) (d : ℕ × ℕ) : Prop :=
  ∀ i, ∀ p ∈ P, ∀ z ∈ J.common i p, ¬(p:ℤ) ∣ z + (M:ℤ)*coord d i

def passes (J : Plan ι) (P : Finset ℕ) (M : ℕ) (e : ι) (x : ℤ) (d : ℕ × ℕ) : Prop :=
  ∀ i, e ∈ J.active i → ∀ p ∈ P, ¬(p:ℤ) ∣ J.shift i e x + (M:ℤ)*coord d i

def forbidden (J : Plan ι) (x : ι → ℤ) (i : Bool) (p : ℕ) :=
  J.common i p ∪ (J.active i).image (fun e => J.shift i e (x e))

omit [Fintype ι] [DecidableEq ι] in
theorem budget (J : Plan ι) (x : ι → ℤ) (i : Bool) (p : ℕ) :
    (J.forbidden x i p).card ≤ 9 :=
  (card_union_le ..).trans ((Nat.add_le_add (J.two i p)
    (card_image_le.trans (J.six i))).trans (by decide))

omit [DecidableEq ι] in
theorem fixed (J : Plan ι) (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (hs : LineBound P N L)
    (hL : 0 < L) (x : ι → ℤ) :
    (N / L)^2 ≤ ((range N ×ˢ range N).filter fun d =>
      J.background P M d ∧ ∀ e, J.passes P M e (x e) d).card := by
  have h (i : Bool) := avoid hp hs (J.forbidden x i) (fun p _ => J.budget x i p)
  choose A ha hsize safe using h
  have hn (i : Bool) : N/L ≤ (A i).card := by
    apply Nat.le_of_mul_le_mul_left _ hL
    exact (Nat.mul_div_le N L).trans (hsize i)
  rw [sq]
  apply (Nat.mul_le_mul (hn true) (hn false)).trans
  rw [← card_product]
  apply card_le_card
  intro d hd
  have hm (i : Bool) : coord d i ∈ A i := by
    cases i
    · exact (mem_product.mp hd).2
    · exact (mem_product.mp hd).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha true (hm true),ha false (hm false)⟩,?_,?_⟩
  · exact fun i p h z hz => safe i _ (hm i) p h z (mem_union_left _ hz)
  · exact fun e i he p h => safe i _ (hm i) p h _
      (mem_union_right _ (mem_image_of_mem _ he))

theorem simultaneous (J : Plan ι) (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M)
    (hs : LineBound P N L) (hL : 0 < L)
    (C : ι → Finset ℤ) (hC : ∀ i, (C i).Nonempty) :
    ∃ E ⊆ range N ×ˢ range N, (N/L)^2 ≤ 2*E.card ∧
      ∀ d ∈ E, J.background P M d ∧ ∀ i,
        (N/L)^2*(C i).card ≤ ((C i).filter fun x => J.passes P M i x d).card * (2*N^2) := by
  have h := JointCounting.select C (range N ×ˢ range N) (J.passes P M)
    (J.background P M) ((N/L)^2) hC (fun x _ => J.fixed hp hs hL x)
  simpa only [card_product,card_range,sq] using h

end Plan
end
end GN06.JointSieve

namespace GN06.ColumnGraph.Concrete.Stage
open GN06.Segments GN06.JointSieve Finset
noncomputable section

open scoped Classical
theorem eight_slots {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Segment} {s j : ℕ} (st : Stage S s j)
    (J : Plan ι) (C : ι → Finset ℤ) (hC : ∀ i, (C i).Nonempty) :
    let N := SizeBudget.length S s j
    let M := baseModulus S (2^s) j
    let P := primes M (advance j)
    ∃ E ⊆ range N ×ˢ range N, (N/2^1450)^2 ≤ 2*E.card ∧
      ∀ d ∈ E, J.background P M d ∧ ∀ i,
        (N/2^1450)^2*(C i).card ≤
          ((C i).filter fun x => J.passes P M i x d).card * (2*N^2) := by
  obtain ⟨hp,hs⟩ := st.pair_sieve
  exact J.simultaneous hp hs (Nat.pow_pos (by decide)) C hC
end
end GN06.ColumnGraph.Concrete.Stage
