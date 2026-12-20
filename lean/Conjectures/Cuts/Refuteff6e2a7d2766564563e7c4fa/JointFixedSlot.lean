import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.SlotError

-- JointFixedError.lean
section
/-! A signed progression parameter for each active slot. The coefficients
of the other coordinate can be arbitrary bounded weights on the original
list. In particular the bound does not assume a sieve on the new label. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.EdgeFourier Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ}

variable {I H : Finset ℤ} {M X N k : ℕ} {r : ℤ} {rev i : Bool}

def shift (rev : Bool) (y : ℕ) : ℤ := if rev then -(y:ℤ) else y

def atCoord (i : Bool) (u y : ℕ) : ℕ × ℕ := if i then (y,u) else (u,y)

theorem coord_self (i : Bool) (u y : ℕ) : Plan.coord (atCoord i u y) i = y := by
  cases i <;> rfl

theorem coord_other (i : Bool) (u y : ℕ) : Plan.coord (atCoord i u y) (!i) = u := by
  cases i <;> rfl

theorem shift_injective (rev : Bool) : Function.Injective (shift rev) := by
  intro x y h
  cases rev <;> simp [shift] at h <;> exact h

theorem product_count (P : ℕ × ℕ → Prop)
    (h : ∀ u ∈ range N, ((range N).filter fun y => P (atCoord i u y)).card * k ≤ N) :
    ((range N ×ˢ range N).filter P).card * k ≤ N^2 := by
  have hh := sum_le_sum h
  rw [← sum_mul, sum_const_nat (m := N) (fun _ _ => rfl),card_range] at hh
  simp only [card_filter] at hh ⊢
  rw [sum_product,sq]
  cases i
  · exact hh
  · rw [sum_comm]
    exact hh

/-- The interval between the two extreme arguments stays in the band. -/
theorem hull (hb : ∀ t ∈ H, ∀ x ∈ I, inBand X (r + (M:ℤ)*(x+t))) :
    ∃ l h : ℤ, (∀ t ∈ H, ∀ x ∈ I, x+t ∈ Icc l h) ∧
      ∀ z ∈ Icc l h, inBand X (r + (M:ℤ)*z) := by
  let B := (I ×ˢ H).image (fun v => v.1+v.2)
  have mem (t) (ht : t ∈ H) (x) (hx : x ∈ I) : x+t ∈ B :=
    mem_image.mpr ⟨(x,t),mem_product.mpr ⟨hx,ht⟩,rfl⟩
  have band (z) (hz : z ∈ B) : inBand X (r + (M:ℤ)*z) := by
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hz
    exact hb t (mem_product.mp hxt).2 x (mem_product.mp hxt).1
  by_cases hn : B.Nonempty
  · refine ⟨B.min' hn,B.max' hn,fun t ht x hx => mem_Icc.mpr
      ⟨B.min'_le _ (mem t ht x hx),B.le_max' _ (mem t ht x hx)⟩,?_⟩
    intro z hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    have lo := (band _ (B.min'_mem hn)).1
    have hi := (band _ (B.max'_mem hn)).2
    have ha := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℤ) M)
    have hc := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℤ) M)
    unfold inBand
    omega
  · refine ⟨1,0,fun t ht x hx => (hn ⟨_,mem t ht x hx⟩).elim,?_⟩
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    omega

set_option maxRecDepth 8192 in
/-- Scaling the other weight by K² improves the threshold to N/K⁸. -/
theorem signed_bound (st : Stage S s j) (hd : Distribution S s j)
    (hr : r.natAbs.Coprime (baseModulus S (2^s) j)) (a : ℤ → ℝ)
    (ha : ∀ x ∈ I, |a x| ≤ ((advance j):ℝ)^2)
    (hb : ∀ y ∈ range (SizeBudget.length S s j), ∀ x ∈ I, inBand (scale (advance j)) (r + ((baseModulus S (2^s) j):ℤ)*(x+shift rev y))) :
    ((range (SizeBudget.length S s j)).filter fun y => ((SizeBudget.length S s j):ℝ) <
      |∑ x ∈ I, a x * ((PrimeWeights.F (baseModulus S (2^s) j)) (r+((baseModulus S (2^s) j):ℤ)*(x+shift rev y)) -
        (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (r+((baseModulus S (2^s) j):ℤ)*(x+shift rev y)))| * ((advance j):ℝ)^8).card * (advance j)^244 ≤ I.card := by
  let D := (range (SizeBudget.length S s j)).image (shift rev)
  obtain ⟨l,h,hi,hband⟩ := hull (H := D) (I := I) (X := (scale (advance j))) (r := r) (M := (baseModulus S (2^s) j))
    (by
      intro t ht x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact hb y hy x hx)
  have hh (x) (hx : x ∈ I) : |((advance j):ℝ)^2 * a x| ≤ ((advance j):ℝ)^4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ((advance j):ℝ))]
    exact (mul_le_mul_of_nonneg_left (ha x hx) (sq_nonneg _)).trans_eq (by ring)
  apply le_trans _ (st.bad_shifts hd hr hi hband (a := fun x => ((advance j):ℝ)^2 * a x) hh)
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn (shift rev) _ (shift_injective rev).injOn
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_image_of_mem _ hy,?_⟩
  simp only [progression,mul_assoc,← mul_sum,abs_mul,abs_of_nonneg (sq_nonneg ((advance j):ℝ))]
  apply he.trans_eq
  ring

end
end GN06.ColumnGraph.Concrete.Joint.Fixed

end

-- JointFixedSlot.lean
section
/-! Replace the two factors in one ordinary middle list. One inactive
factor represents a duplicated label and contributes exactly one. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.EdgeFourier Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ}

structure Sheet where
  xs : Finset ℤ
  rev : Bool
  active : Bool → Bool
  origin : Bool → ℤ

namespace Sheet

variable {M N X k : ℕ} {T : Sheet} {x : ℤ} {d : ℕ × ℕ} {i : Bool} {y : ℕ}
  {F G : ℤ → ℝ} {P : Finset ℕ}

def entry (T : Sheet) (M : ℕ) (i : Bool) (x : ℤ) (y : ℕ) : ℤ :=
  T.origin i + (M:ℤ)*(x + shift T.rev y)

structure Ready (T : Sheet) (M X k N : ℕ) : Prop where
  upper : T.xs.card ≤ N
  lower : N ≤ T.xs.card*k^6
  unit : ∀ i, T.active i → (T.origin i).natAbs.Coprime M
  band : ∀ i, T.active i → ∀ y ∈ range N, ∀ x ∈ T.xs, inBand X (T.entry M i x y)

theorem Ready.nonempty (h : T.Ready M X k N) (hn : 0 < N) : T.xs.Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le h.lower))

def weight (T : Sheet) (M : ℕ) (W : ℤ → ℝ) (i : Bool) (x : ℤ) (y : ℕ) : ℝ :=
  if T.active i then W (T.entry M i x y) else 1

def other (T : Sheet) (M : ℕ) (F G : ℤ → ℝ) (i : Bool) (x : ℤ) (u : ℕ) : ℝ :=
  if i then T.weight M G false x u else T.weight M F true x u

def err (T : Sheet) (M : ℕ) (F G : ℤ → ℝ) (i : Bool) (d : ℕ × ℕ) : ℝ :=
  ∑ x ∈ T.xs, T.other M F G i x (Plan.coord d (!i)) *
    (T.weight M F i x (Plan.coord d i) - T.weight M G i x (Plan.coord d i))

def bad (T : Sheet) (M k N : ℕ) (F G : ℤ → ℝ) (i : Bool) :=
  (range N ×ˢ range N).filter fun d => (N:ℝ) < |T.err M F G i d| * (k:ℝ)^8

def prod (T : Sheet) (M : ℕ) (W : ℤ → ℝ) (d : ℕ × ℕ) (x : ℤ) : ℝ :=
  T.weight M W true x d.1 * T.weight M W false x d.2

theorem telescope (T : Sheet) (M : ℕ) (F G : ℤ → ℝ) (d : ℕ × ℕ) :
    (∑ x ∈ T.xs, T.prod M F d x) - (∑ x ∈ T.xs, T.prod M G d x) =
      T.err M F G true d + T.err M F G false d := by
  rw [err,err,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [prod,other,Plan.coord,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,↓reduceIte]
  ring

theorem Ready.bounded {W : ℤ → ℝ} (h : T.Ready M X k N)
    (hk : 0 < k) (hw : ∀ z, inBand X z → 0 ≤ W z ∧ W z ≤ (k:ℝ)^2)
    (i : Bool) (hx : x ∈ T.xs) (hy : y ∈ range N) :
    0 ≤ T.weight M W i x y ∧ T.weight M W i x y ≤ (k:ℝ)^2 := by
  unfold weight
  split
  · rename_i hi
    exact hw _ (h.band i hi y hy x hx)
  · exact ⟨zero_le_one,one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ k)⟩

theorem Ready.prime_bounds (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j)
    (i : Bool) (hx : x ∈ T.xs) (hy : y ∈ range (SizeBudget.length S s j)) :
    0 ≤ T.weight (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) i x y ∧ T.weight (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) i x y ≤ ((advance j):ℝ)^2 := by
  apply h.bounded st.large.pos _ i hx hy
  intro z hz
  obtain ⟨h1,h2,_⟩ := (st.pair_estimate hd).prime z hz
  exact ⟨h1,h2⟩

theorem Ready.model_bounds (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j)
    (i : Bool) (hx : x ∈ T.xs) (hy : y ∈ range (SizeBudget.length S s j)) :
    0 ≤ T.weight (baseModulus S (2^s) j) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i x y ∧ T.weight (baseModulus S (2^s) j) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i x y ≤ ((advance j):ℝ)^2 := by
  apply h.bounded st.large.pos _ i hx hy
  intro z hz
  obtain ⟨h1,h2,_⟩ := (st.pair_estimate hd).model z hz
  exact ⟨h1,h2.trans (st.pair_estimate hd).large⟩

theorem Ready.other_bound (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j)
    (i : Bool) (hx : x ∈ T.xs) (hy : y ∈ range (SizeBudget.length S s j)) :
    |T.other (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i x y| ≤ ((advance j):ℝ)^2 := by
  cases i
  · obtain ⟨ha,hb⟩ := h.prime_bounds st hd true hx hy
    exact (abs_of_nonneg ha).trans_le hb
  · obtain ⟨ha,hb⟩ := h.model_bounds st hd false hx hy
    exact (abs_of_nonneg ha).trans_le hb

set_option maxRecDepth 8192 in
theorem Ready.bad_small (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j) (i : Bool) :
    (T.bad (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i).card * (advance j)^244 ≤ (SizeBudget.length S s j)^2 := by
  apply product_count (i := i)
  intro u hu
  by_cases hi : T.active i
  · have hb := signed_bound (rev := T.rev) st hd (h.unit i hi)
      (fun x => T.other (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i x u)
      (fun x hx => h.other_bound st hd i hx hu) (h.band i hi)
    simp only [err,coord_self,coord_other,weight,hi,↓reduceIte]
    exact hb.trans h.upper
  · simp [err,weight,hi,not_lt.mpr (Nat.cast_nonneg (α := ℝ) (SizeBudget.length S s j))]

end Sheet
end
end GN06.ColumnGraph.Concrete.Joint.Fixed

end
