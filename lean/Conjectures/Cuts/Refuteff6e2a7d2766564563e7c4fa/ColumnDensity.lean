import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Extract
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeTransfer

-- ColumnGraph.lean
section
/-! The single-column graph, including two additional tests on the
endpoints. Those tests do not appear in the repeated labels. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.EdgeTransfer GN06.Intersections GN06.GridStep Finset

noncomputable section
variable {s a b z : ℕ} {S : Segment}

abbrev sites (s : ℕ) := Fin (dimension s)
abbrev coords (s : ℕ) := sites s → ℤ
def size (s : ℕ) := 16 * 2^s
def all (s : ℕ) : Finset ℕ := range (size s + 2)

def link (S : Segment) (a : ℕ) := Standard.edge (exits S) (entries S) a

def edge (S : Segment) (s a : ℕ) : Reuse.Edge :=
  if a < size s then link S a
  else if a = size s then ⟨0,1,0,0⟩ else ⟨6*2^s,6*2^s+1,0,0⟩

theorem edge_ordered (S : Segment) (s a : ℕ) :
    (edge S s a).u < (edge S s a).v ∧ (edge S s a).v < dimension s := by
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  unfold edge
  split
  · rename_i ha
    exact ⟨Standard.edge_increasing _ _ _,
      (Standard.edge_layered (exits S) (entries S) (b := 2^s) ha).2.1⟩
  · split <;> dsimp [dimension] <;> omega

def U (S : Segment) (s a : ℕ) : sites s :=
  ⟨(edge S s a).u, (edge_ordered S s a).1.trans (edge_ordered S s a).2⟩

def V (S : Segment) (s a : ℕ) : sites s := ⟨(edge S s a).v,(edge_ordered S s a).2⟩

theorem edges_distinct (ha : a ∈ all s) (hz : z ∈ all s)
    (hu : U S s a = U S s z) (hv : V S s a = V S s z) : a = z := by
  have h₁ : (edge S s a).u = (edge S s z).u := congrArg Fin.val hu
  have h₂ : (edge S s a).v = (edge S s z).v := congrArg Fin.val hv
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  simp only [all, mem_range] at ha hz
  by_cases ha' : a < size s <;> by_cases hz' : z < size s
  · rw [edge,edge,ite_eq_left ha',ite_eq_left hz'] at h₁ h₂
    exact Standard.edge_indices _ _ h₁ h₂
  · simp only [edge,ha',hz',link,Standard.edge,↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ <;> dsimp only at h₁ h₂ <;> omega
  · simp only [edge,ha',hz',link,Standard.edge,↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ <;> dsimp only at h₁ h₂ <;> omega
  · simp only [edge,ha',hz',↓reduceIte] at h₁
    split_ifs at h₁ <;> dsimp only at h₁ <;> omega

def codeAt (s i a : ℕ) : ℕ :=
  if a < size s then
    if i % 6 < 2 then (a % 16)/2 else 2*(a % 16/8)+a % 2
  else 8

theorem codeAt_lt (s i a : ℕ) : codeAt s i a < 9 := by
  unfold codeAt
  split_ifs <;> omega

theorem touches {i : sites s} (h : Touch (U S s) (V S s) i a) :
    (edge S s a).u = i.val ∨ (edge S s a).v = i.val :=
  h.imp (congrArg Fin.val) (congrArg Fin.val)

theorem codeAt_inj {i : sites s} (ha : a ∈ all s) (hz : z ∈ all s)
    (hta : Touch (U S s) (V S s) i a) (htz : Touch (U S s) (V S s) i z)
    (heq : codeAt s i.val a = codeAt s i.val z) : a = z := by
  have h₁ := touches hta
  have h₂ := touches htz
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  simp only [all,mem_range] at ha hz
  by_cases ha' : a < size s <;> by_cases hz' : z < size s
  · simp only [codeAt,ha',hz',↓reduceIte] at heq
    simp only [edge,ha',hz',link,Standard.edge,↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ heq <;> dsimp only at h₁ h₂ <;> omega
  · simp only [codeAt,ha',hz',↓reduceIte] at heq
    split at heq <;> omega
  · simp only [codeAt,ha',hz',↓reduceIte] at heq
    split at heq <;> omega
  · simp only [edge,ha',hz',↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ <;> dsimp only at h₁ h₂ <;> omega

theorem degree {i : sites s} (ha : a ∈ all s) (ht : Touch (U S s) (V S s) i a) :
    (((all s).erase a).filter (Touch (U S s) (V S s) i)).card ≤ 8 := by
  let T := (all s).filter (Touch (U S s) (V S s) i)
  have hT : T.card ≤ 9 := by
    have hs : T.image (codeAt s i.val) ⊆ range 9 := by
      intro k hk
      obtain ⟨e,_,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (codeAt_lt _ _ _)
    have hinj : Set.InjOn (codeAt s i.val) ↑T := by
      intro e he f hf
      exact codeAt_inj (mem_filter.mp he).1 (mem_filter.mp hf).1
        (mem_filter.mp he).2 (mem_filter.mp hf).2
    have hx := card_le_card hs
    rw [card_image_of_injOn hinj, card_range] at hx
    exact hx
  have ha' : a ∈ T := mem_filter.mpr ⟨ha,ht⟩
  rw [filter_erase, card_erase_of_mem ha']
  omega

theorem simple (S : Segment) (s : ℕ) : Simple (all s) (U S s) (V S s) 8 := by
  constructor
  · intro e he f hf hne ht ht'
    have ho : U S s e < V S s e := (edge_ordered S s e).1
    have ho' : U S s f < V S s f := (edge_ordered S s f).1
    apply hne
    rcases ht with ha|ha <;> rcases ht' with hz|hz
    · exact False.elim (ho.ne (ha.symm.trans hz))
    · exact edges_distinct hf he ha hz
    · rw [ha,hz] at ho'
      exact False.elim (ho.not_ge ho'.le)
    · exact False.elim (ho.ne (ha.symm.trans hz))
  · exact fun _ ha => degree ha (Or.inl rfl)
  · exact fun _ ha => degree ha (Or.inr rfl)


theorem degree_all (S : Segment) (s : ℕ) (i : sites s) :
    ((all s).filter (Touch (U S s) (V S s) i)).card ≤ 9 := by
  let T := (all s).filter (Touch (U S s) (V S s) i)
  change T.card ≤ 9
  by_cases h : T.Nonempty
  · obtain ⟨a,ha⟩ := h
    have hx := degree (mem_filter.mp ha).1 (mem_filter.mp ha).2
    rw [filter_erase, card_erase_of_mem ha] at hx
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    decide

/-- The first two shifts feed the ordinary joint on the right of a gap.
The final two shifts feed the ordinary joint on the left of a gap. -/
def value (S : Segment) (s a : ℕ) (x : coords s) : ℤ :=
  if a < size s then x (V S s a) - x (U S s a) + (link S a).delta
  else x (U S s a) - x (V S s a) - if a = size s then 2 else 0

theorem value_label (ha : a < size s) (x : coords s) :
    value S s a x = (diagram S s).H.label (dimension s) (extendZero x)
      Reuse.origin (link S a) := by
  have h₁ : (U S s a).val = (link S a).u := by simp [U,edge,ha]
  have h₂ : (V S s a).val = (link S a).v := by simp [V,edge,ha]
  rw [value,ite_eq_left ha, Form.label,← h₁,← h₂,extendZero_apply,extendZero_apply,
    eval_origin,eval_origin, add_zero,sub_zero]

abbrev Bad := ℕ → Finset ℤ

def pass (S : Segment) (s : ℕ) (Y : Bad) (x : coords s) : Prop :=
  ∀ a ∈ all s, size s ≤ a → value S s a x ∉ Y a

def raw (S : Segment) (s : ℕ) (f : ℕ → ℤ → ℝ) (Y : Bad) (a : ℕ) (x : coords s) : ℝ :=
  if a < size s then f a (value S s a x) else if value S s a x ∈ Y a then 0 else 1

def reference (S : Segment) (s : ℕ) (g : ℕ → ℤ → ℝ) (a : ℕ) (x : coords s) : ℝ :=
  if a < size s then g a (value S s a x) else 1

def useful (S : Segment) (s k : ℕ) (Y : Bad) (Ω : Finset (coords s)) : Finset (coords s) :=
  open scoped Classical in
  Ω.filter (fun x => pass S s Y x ∧ ∀ a < size s, High (2^s) k (value S s a x).toNat)

def margins (s : ℕ) (Y : Bad) (i j : ℕ) (z : ℤ) : Prop :=
  (i = 0 → j = 1 → z-2 ∉ Y (size s)) ∧
  (i = 6*2^s → j = 6*2^s+1 → z ∉ Y (size s+1))

variable {Y : Bad} {k M : ℕ} {Ω : Finset (coords s)} {x : coords s}

theorem pass.margins_ok (hx : pass S s Y x) :
    ∀ i < dimension s, ∀ j < dimension s, margins s Y i j (extendZero x i - extendZero x j) := by
  intro i hi j hj
  constructor
  · rintro rfl rfl
    have h := hx (size s) (mem_range.mpr (by omega)) le_rfl
    have h₁ : (U S s (size s)).val = 0 := by simp [U,edge]
    have h₂ : (V S s (size s)).val = 1 := by simp [V,edge]
    rw [← h₁,← h₂,extendZero_apply,extendZero_apply]
    simpa only [value,lt_self_iff_false,↓reduceIte] using h
  · rintro rfl rfl
    have h := hx (size s+1) (mem_range.mpr (by omega)) (by omega)
    have h₁ : (U S s (size s+1)).val = 6*2^s := by simp [U,edge]
    have h₂ : (V S s (size s+1)).val = 6*2^s+1 := by simp [V,edge]
    rw [← h₂,← h₁,extendZero_apply,extendZero_apply]
    simpa [value] using h

theorem useful_admits (S : Segment) (s k : ℕ) (Y : Bad) (Ω : Finset (coords s)) :
    (diagram S s).Admits (useful S s k Y Ω)
      (fun _ p => High (2^s) k p.toNat) (margins s Y) := by
  classical
  intro x hx
  obtain ⟨_,hgood,hx⟩ := mem_filter.mp hx
  refine ⟨?_, hgood.margins_ok⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have h : a < size s := mem_range.mp ha
  have hr := hx a h
  rw [value_label h] at hr
  exact hr

theorem useful_subset : useful S s k Y Ω ⊆ Ω := by
  classical
  exact filter_subset ..

end
end GN06.ColumnGraph

end

-- ColumnDensity.lean
section
/-! Adjoin the two boundary tests with reference weight one. This lets
the same graph comparison control the exceptional differences before
extracting a common chain of strides. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.EdgeTransfer GN06.Intersections GN06.GridStep Finset

noncomputable section

variable {s k M a : ℕ} {S : Segment} {Y : Bad} {Ω : Finset (coords s)}
  {f g : ℕ → ℤ → ℝ} {D B ε : ℝ} {c : coords s} {n : sites s → ℕ}

def exceptions (S : Segment) (s : ℕ) (Y : Bad) (Ω : Finset (coords s)) (a : ℕ) :=
  Ω.filter (fun x => value S s a x ∈ Y a)

structure Estimates (S : Segment) (s k : ℕ) (Y : Bad) (Ω : Finset (coords s))
    (f g : ℕ → ℤ → ℝ) (D B ε : ℝ) : Prop where
  nonempty : Ω.Nonempty
  one : 1 ≤ B
  large : B ≤ D
  error : 0 ≤ ε
  small : (all s).card * ε ≤ 1/2
  support : ∀ a < size s, ∀ x ∈ Ω, f a (value S s a x) ≠ 0 → High (2^s) k (value S s a x).toNat
  primes : ∀ a < size s, ∀ x ∈ Ω, 0 ≤ f a (value S s a x) ∧ f a (value S s a x) ≤ D
  model : ∀ a < size s, ∀ x ∈ Ω, 0 ≤ g a (value S s a x) ∧ g a (value S s a x) ≤ B
  single : ∀ a < size s, Bilinear Ω (U S s a) (V S s a)
    (fun x => f a (value S s a x) - g a (value S s a x)) (D^8) ε
  rare : ∀ a ∈ all s, size s ≤ a →
    (exceptions S s Y Ω a).card * (D^8 * D^8) ≤ ε * Ω.card

theorem value_congr {x y : coords s}
    (hx : x (U S s a) = y (U S s a)) (hy : x (V S s a) = y (V S s a)) :
    value S s a x = value S s a y := by
  simp only [value,hx,hy]

theorem Estimates.comparison (h : Estimates S s k Y Ω f g D B ε) :
    Comparison (all s) (U S s) (V S s) 8 Ω (raw S s f Y) (reference S s g) D B ε := by
  refine ⟨simple S s,h.nonempty,h.one.trans h.large,h.one,h.large,h.error,h.small,?_,?_,?_,?_,?_⟩
  · intro a x y hx hy
    simp only [raw,value_congr hx hy]
  · intro a x y hx hy
    simp only [reference,value_congr hx hy]
  · intro a _ x hx
    unfold raw
    split
    · rename_i ha
      exact h.primes a ha _ hx
    · split
      · exact ⟨le_rfl,zero_le_one.trans (h.one.trans h.large)⟩
      · exact ⟨zero_le_one,h.one.trans h.large⟩
  · intro a _ x hx
    unfold reference
    split
    · rename_i ha
      exact h.model a ha _ hx
    · exact ⟨zero_le_one,h.one⟩
  · intro a ha
    by_cases hi : a < size s
    · simpa only [raw,reference,hi,↓reduceIte] using h.single a hi
    · let T := exceptions S s Y Ω a
      have he : Ω ∩ T = T := inter_eq_right.mpr (filter_subset ..)
      have hsmall : (Ω ∩ T).card * (D^8 * D^8) ≤ ε * Ω.card := by
        rw [he]
        exact h.rare a ha (le_of_not_gt hi)
      have hc := bilinear_exception (i := U S s a) (j := V S s a) hsmall
      intro A B hA hB h₁ h₂
      have ht := hc A B hA hB h₁ h₂
      apply le_trans (le_of_eq ?_) ht
      congr 1
      apply sum_congr rfl
      intro x hx
      simp only [T, exceptions, mem_filter, hx, true_and, raw, reference, hi, ↓reduceIte]

theorem Estimates.supported (h : Estimates S s k Y Ω f g D B ε)
    (x : coords s) (hx : x ∈ Ω) (hn : ∀ a ∈ all s, raw S s f Y a x ≠ 0) :
    x ∈ useful S s k Y Ω := by
  classical
  refine mem_filter.mpr ⟨hx,?_,?_⟩
  · intro a ha ha' he
    apply hn a ha
    simp only [raw, not_lt.mpr ha', he, ↓reduceIte]
  · intro a ha
    apply h.support a ha x hx
    simpa only [raw,ha,↓reduceIte] using hn a (mem_range.mpr (by omega))

/-- The sieve lower bound may be any positive proportion 1/P.
The last two inequalities allocate half to the analytic error and
half to converting a weighted mass to an ordinary cardinality. -/
structure Loss (s P R : ℕ) (D B ε : ℝ) : Prop where
  positive : 0 < P
  small : 4 * P * (all s).card * ε * B^(all s).card ≤ 1
  enough : 2 * P * D^(all s).card ≤ R

variable {P R : ℕ}

theorem Estimates.count (h : Estimates S s k Y (box M c n) f g D B ε)
    (hl : Loss s P R D B ε)
    (hm : ((box M c n).card : ℝ) ≤ P * mass (box M c n) (all s) (reference S s g)) :
    (box M c n).card ≤ R * (useful S s k Y (box M c n)).card := by
  apply h.comparison.density h.supported
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hl.positive
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (P:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hl.enough (Nat.cast_nonneg (box M c n).card)
  have h₂ := mul_le_mul_of_nonneg_right hl.small
    (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg (box M c n).card))
  have h₃ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg R)
  unfold charge
  linarith

end
end GN06.ColumnGraph

end
