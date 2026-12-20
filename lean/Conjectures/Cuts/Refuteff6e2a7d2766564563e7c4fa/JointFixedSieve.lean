import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixedSlot

-- JointFixedCount.lean
section
/-! Quantitative conversion from the model product to a genuine prime
list, together with the cost of taking all exceptional sets at once. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.EdgeFourier Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ}

variable {M N k L : ℕ}

theorem model_floor (hl : 0 < L) (hkl : 8*L ≤ k) (hkn : k ≤ N) :
    16*N^2 ≤ (N/L)^2*k^2 := by
  have hl' : L ≤ N := by omega
  have ht := Nat.mod_add_div N L
  have hm := Nat.mod_lt N hl
  have hh := Nat.mul_le_mul_left L (Nat.one_le_div_iff hl |>.mpr hl')
  have hs : 4*N ≤ (N/L)*k := by
    rw [Nat.mul_comm _ k]
    apply le_trans _ (Nat.mul_le_mul_right _ hkl)
    rw [Nat.mul_assoc]
    omega
  simpa only [Nat.mul_pow,Nat.reducePow] using Nat.pow_le_pow_left hs 2

theorem model_list {a b : ℕ} (hn : 0 < N) (hfloor : 16*N^2 ≤ (N/L)^2*k^2)
    (ha : N ≤ a*k^6) (hb : (N/L)^2*a ≤ b*(2*N^2)) :
    8*N ≤ b*k^8 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*N^2 by positivity)
  calc
    _ = 16*N^2*N := by ring
    _ ≤ ((N/L)^2*k^2)*(a*k^6) := Nat.mul_le_mul hfloor ha
    _ = (N/L)^2*a*k^8 := by ring
    _ ≤ b*(2*N^2)*k^8 := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem retain {α : Type*} [DecidableEq α] {A B : Finset α}
    (hk : 16 ≤ k) (hfloor : 16*N^2 ≤ (N/L)^2*k^2)
    (ha : (N/L)^2 ≤ 2*A.card) (hb : B.card*k^244 ≤ 16*N^2) :
    N^2 ≤ (A \ B).card*k^2 := by
  have hp : 0 < k := by omega
  have hb' : B.card*k^2 ≤ N^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
    apply le_trans _ hb
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hk).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have hh := hfloor.trans (Nat.mul_le_mul_right _ ha)
  have h := Nat.mul_le_mul_right (k^2) (card_le_card_sdiff_add_card (s := A) (t := B))
  rw [Nat.add_mul] at h
  rw [Nat.mul_assoc] at hh
  omega

theorem transfer_real {a b f g u v : ℝ} (hk : 0 ≤ a)
    (hm : 8*b ≤ g*a^8) (he : f - g = u + v)
    (hu : |u| * a^8 ≤ b) (hv : |v| * a^8 ≤ b) : 6*b ≤ f*a^8 := by
  have h1 := (mul_le_mul_of_nonneg_right (neg_le_abs u) (pow_nonneg hk 8)).trans hu
  have h2 := (mul_le_mul_of_nonneg_right (neg_le_abs v) (pow_nonneg hk 8)).trans hv
  have hh := congrArg (fun t => t*a^8) he
  linarith only [h1,h2,hh,hm]

namespace Sheet

variable {T : Sheet} {x : ℤ} {d : ℕ × ℕ} {i : Bool} {P : Finset ℕ}

def clean (T : Sheet) (M : ℕ) (P : Finset ℕ) (d : ℕ × ℕ) (x : ℤ) : Prop :=
  ∀ i, T.active i → ∀ p ∈ P, ¬(p:ℤ) ∣ T.entry M i x (Plan.coord d i)

def genuine (T : Sheet) (M : ℕ) (d : ℕ × ℕ) (x : ℤ) : Prop :=
  ∀ i, T.active i → (T.entry M i x (Plan.coord d i)).toNat.Prime

theorem coord_mem (hd : d ∈ range N ×ˢ range N) (i : Bool) :
    Plan.coord d i ∈ range N := by
  cases i
  · exact (mem_product.mp hd).2
  · exact (mem_product.mp hd).1

theorem Ready.model_lower (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j) (hm : d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j)) :
    ((T.xs.filter (T.clean (baseModulus S (2^s) j) (primes (baseModulus S (2^s) j) (advance j)) d)).card:ℝ) ≤ ∑ x ∈ T.xs, T.prod (baseModulus S (2^s) j) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) d x := by
  have one (x) (hx : x ∈ T.xs) (hc : T.clean (baseModulus S (2^s) j) (primes (baseModulus S (2^s) j) (advance j)) d x) (i : Bool) :
      1 ≤ T.weight (baseModulus S (2^s) j) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i x (Plan.coord d i) := by
    unfold weight
    split
    · rename_i hi
      exact ((st.pair_estimate hd).model _ (h.band i hi _ (coord_mem hm i) x hx)).2.2
        (hc i hi)
    · exact le_rfl
  rw [card_filter,Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  split
  · rename_i hc
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one x hx hc true) (one x hx hc false)
  · rw [Nat.cast_zero]
    exact mul_nonneg (h.model_bounds st hd true hx (mem_product.mp hm).1).1
      (h.model_bounds st hd false hx (mem_product.mp hm).2).1

theorem Ready.prime_upper (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j) (hm : d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j)) :
    (∑ x ∈ T.xs, T.prod (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) d x) ≤
      ((T.xs.filter (T.genuine (baseModulus S (2^s) j) d)).card:ℝ) * ((advance j):ℝ)^4 := by
  rw [card_filter,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro x hx
  split
  · rw [Nat.cast_one,one_mul]
    obtain ⟨_,ht⟩ := h.prime_bounds st hd true hx (mem_product.mp hm).1
    obtain ⟨hf,hf'⟩ := h.prime_bounds st hd false hx (mem_product.mp hm).2
    exact (mul_le_mul ht hf' hf (sq_nonneg _)).trans_eq (by ring)
  · rename_i hc
    have he : T.prod (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) d x = 0 := by
      by_contra hn
      apply hc
      intro i hi
      apply ((st.pair_estimate hd).prime _ (h.band i hi _ (coord_mem hm i) x hx)).2.2
      intro hz
      apply hn
      have hw : T.weight (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) i x (Plan.coord d i) = 0 := by
        rw [weight,ite_eq_left hi,hz]
      cases i
      · exact mul_eq_zero_of_right _ hw
      · exact mul_eq_zero_of_left hw _
    rw [he,Nat.cast_zero,zero_mul]

theorem Ready.many_primes (h : T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (st : Stage S s j) (hd : Distribution S s j) (hm : d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j))
    (hc : 8*(SizeBudget.length S s j) ≤ (T.xs.filter (T.clean (baseModulus S (2^s) j) (primes (baseModulus S (2^s) j) (advance j)) d)).card*(advance j)^8)
    (he : ∀ i, d ∉ T.bad (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i) :
    6*(SizeBudget.length S s j) ≤ (T.xs.filter (T.genuine (baseModulus S (2^s) j) d)).card*(advance j)^12 := by
  have hm' := (mul_le_mul_of_nonneg_right (h.model_lower st hd hm)
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) (advance j)) 8))
  have hub : (8:ℝ)*(SizeBudget.length S s j) ≤ _ := le_trans (by exact_mod_cast hc) hm'
  have hsmall (i) : |T.err (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) i d| * ((advance j):ℝ)^8 ≤ (SizeBudget.length S s j) :=
    not_lt.mp fun hh => he i (mem_filter.mpr ⟨hm,hh⟩)
  have hmain := transfer_real (Nat.cast_nonneg (advance j)) hub
    (T.telescope (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) d) (hsmall true) (hsmall false)
  have hr := hmain.trans (mul_le_mul_of_nonneg_right (h.prime_upper st hd hm)
    (pow_nonneg (Nat.cast_nonneg _) _))
  rw [mul_assoc,← pow_add] at hr
  exact_mod_cast hr

end Sheet
end
end GN06.ColumnGraph.Concrete.Joint.Fixed

end

-- JointFixedSieve.lean
section
/-! Simultaneous true-prime lists for at most eight slots. Each of the
two independent coordinates has two common offsets and at most six
additional forbidden residues, one for each active slot. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.EdgeFourier Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ}

variable {ι : Type} [Fintype ι] {M N : ℕ} {P : Finset ℕ}
  {T : ι → Sheet} {common : Bool → ℕ → Finset ℤ}

def Sheet.residue (T : Sheet) (M : ℕ) (i : Bool) (x : ℤ) : ℤ :=
  if T.rev then -(T.origin i + (M:ℤ)*x) else T.origin i + (M:ℤ)*x

def active (T : ι → Sheet) (i : Bool) := univ.filter fun e => (T e).active i

def plan (T : ι → Sheet) (common : Bool → ℕ → Finset ℤ) (M : ℕ)
    (hc : ∀ i p, (common i p).card ≤ 2) (ht : ∀ i, (active T i).card ≤ 6) : Plan ι where
  common := common
  active := active T
  shift := fun i e => (T e).residue M i
  two := hc
  six := ht

theorem clean_of_passes {e : ι} {x : ℤ} {d : ℕ × ℕ}
    {hc : ∀ i p, (common i p).card ≤ 2} {ht : ∀ i, (active T i).card ≤ 6}
    (h : (plan T common M hc ht).passes P M e x d) : (T e).clean M P d x := by
  intro i hi p hp hd
  apply h i (mem_filter.mpr ⟨mem_univ e,hi⟩) p hp
  change (p:ℤ) ∣ (T e).residue M i x + (M:ℤ)*Plan.coord d i
  unfold Sheet.residue
  unfold Sheet.entry shift at hd
  cases hr : (T e).rev
  · simp only [hr,Bool.false_eq_true,↓reduceIte] at hd ⊢
    rwa [mul_add,← add_assoc] at hd
  · simp only [hr,↓reduceIte] at hd ⊢
    rw [show -((T e).origin i + (M:ℤ)*x) + (M:ℤ)*Plan.coord d i =
        -((T e).origin i + (M:ℤ)*(x + -(Plan.coord d i:ℤ))) by ring]
    exact dvd_neg.mpr hd

def exceptions (T : ι → Sheet) (M k N : ℕ) (F G : ℤ → ℝ) : Finset (ℕ × ℕ) :=
  (univ : Finset (ι × Bool)).biUnion fun a => (T a.1).bad M k N F G a.2

theorem exceptions_small (st : Stage S s j) (hd : Distribution S s j)
    (hn : Fintype.card ι ≤ 8) (hr : ∀ e, (T e).Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j)) :
    (exceptions T (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j)))).card*(advance j)^244 ≤ 16*(SizeBudget.length S s j)^2 := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_sum (fun a _ => (hr a.1).bad_small st hd a.2)).trans
  rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_prod,Fintype.card_bool]
  exact Nat.mul_le_mul_right _ (by omega)

theorem free_of_exceptions {d : ℕ × ℕ} {e : ι} {k : ℕ} {F G : ℤ → ℝ}
    (hd : d ∉ exceptions T M k N F G) (i : Bool) : d ∉ (T e).bad M k N F G i :=
  fun hx => hd (mem_biUnion.mpr ⟨(e,i),mem_univ _,hx⟩)

set_option maxRecDepth 8192 in
theorem select [DecidableEq ι] (st : Stage S s j) (hd : Distribution S s j)
    (hn : Fintype.card ι ≤ 8) (hr : ∀ e, (T e).Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j))
    (hc : ∀ i p, (common i p).card ≤ 2) (ht : ∀ i, (active T i).card ≤ 6) :
    ∃ D ⊆ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j), (SizeBudget.length S s j)^2 ≤ D.card*(advance j)^2 ∧ ∀ d ∈ D,
      (∀ i, ∀ p ∈ (primes (baseModulus S (2^s) j) (advance j)), ∀ z ∈ common i p, ¬(p:ℤ) ∣ z + ((baseModulus S (2^s) j):ℤ)*Plan.coord d i) ∧
      ∀ e, 6*(SizeBudget.length S s j) ≤ ((T e).xs.filter ((T e).genuine (baseModulus S (2^s) j) d)).card*(advance j)^12 := by
  let J := plan T common (baseModulus S (2^s) j) hc ht
  obtain ⟨E,hs,he,ha⟩ := st.eight_slots J (fun e => (T e).xs)
    (fun e => (hr e).nonempty st.pair_length)
  let B := exceptions T (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j)))
  have hfloor : 16*(SizeBudget.length S s j)^2 ≤ ((SizeBudget.length S s j)/2^1450)^2*(advance j)^2 := by
    apply model_floor (Nat.pow_pos (by decide))
    · exact (Nat.mul_le_mul_right _ (by decide : 8 ≤ 4*1568)).trans st.large.leaf
    · exact (Nat.le_self_pow (by decide : 132 ≠ 0) _).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans st.room)
  refine ⟨E \ B,sdiff_subset.trans hs,
    retain ((by decide : 16 ≤ 6002).trans st.pair_width) hfloor he
      (exceptions_small st hd hn hr),?_⟩
  intro d hd'
  obtain ⟨hdE,hdB⟩ := mem_sdiff.mp hd'
  obtain ⟨hcommon,hpassed⟩ := ha d hdE
  refine ⟨hcommon,fun e => (hr e).many_primes st hd (hs hdE) ?_ (free_of_exceptions hdB)⟩
  have hb := model_list st.pair_length hfloor (hr e).lower (hpassed e)
  apply hb.trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,clean_of_passes (hc := hc) (ht := ht)
    (mem_filter.mp hx).2⟩

end
end GN06.ColumnGraph.Concrete.Joint.Fixed

end
