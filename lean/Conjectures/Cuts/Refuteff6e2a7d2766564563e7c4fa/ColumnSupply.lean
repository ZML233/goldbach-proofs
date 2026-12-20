import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.RoughColumn

/-! Reduction to single-label estimates and two bounds for exceptional
sets of differences. The original anchor set is defined by these tests.
The final common fine box is extracted only after these estimates hold. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.EdgeTransfer GN06.Intersections GN06.GridStep Finset

noncomputable section
open scoped Classical

variable {s k M a : ℕ} {S : Segment} {Y : Bad} {c : coords s} {n : sites s → ℕ}
  {x : coords s} {f g : ℕ → ℤ → ℝ} {D B ε : ℝ}

/-- Fixing one endpoint difference costs only one choice for one
coordinate, even within a prescribed residue class. -/
theorem exceptions_card (hm : 0 < M) (ha : size s ≤ a) :
    (exceptions S s Y (box M c n) a).card * n (U S s a) ≤
      (box M c n).card * (Y a).card := by
  let i := U S s a
  let j := V S s a
  have hj : j ≠ i := (show i < j from (edge_ordered S s a).1).ne'
  let T := exceptions S s Y (box M c n) a
  let h : coords s × ℕ → coords s × ℤ :=
    fun z => (sampled z.1 i M c z.2,value S s a z.1)
  have hinj : Function.Injective h := by
    rintro ⟨x,t⟩ ⟨y,u⟩ he
    obtain ⟨hz,hv⟩ := Prod.mk.inj he
    change sampled x i M c t = sampled y i M c u at hz
    have hj' : x j = y j := by
      simpa only [sampled,Function.update_of_ne hj] using congrFun hz j
    change value S s a x = value S s a y at hv
    simp only [value,not_lt.mpr ha,↓reduceIte] at hv
    have hi : x i = y i := by
      change x i - x j - _ = y i - y j - _ at hv
      rw [hj'] at hv
      omega
    have he' : record i M c ⟨x,t⟩ = record i M c ⟨y,u⟩ := Prod.ext hz hi
    exact congrArg (fun z : (_ : coords s) × ℕ => (z.1,z.2)) (record_injective i c hm he')
  have hb : (T ×ˢ range (n i)).card ≤ (box M c n ×ˢ Y a).card := by
    apply card_le_card_of_injOn h _ hinj.injOn
    intro z hz
    obtain ⟨hx,ht⟩ := mem_product.mp hz
    obtain ⟨ho,hx⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_sampled ho (mem_range.mp ht),hx⟩
  rw [card_product, card_range, card_product] at hb
  exact hb

theorem rare_of_card (hm : 0 < M) (ha : size s ≤ a) (hi : 0 < n (U S s a))
    (hy : (Y a).card * (D^8 * D^8) ≤ ε * n (U S s a)) :
    (exceptions S s Y (box M c n) a).card * (D^8 * D^8) ≤ ε * (box M c n).card := by
  have h : (↑(exceptions S s Y (box M c n) a).card : ℝ) * n (U S s a) ≤
      (box M c n).card * (Y a).card := by
    exact_mod_cast exceptions_card (S := S) (Y := Y) (n := n) (c := c) hm ha
  have h₁ := mul_le_mul_of_nonneg_right h
    (mul_self_nonneg (D^8))
  have h₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (box M c n).card)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hi)
  linarith

structure BoxSpec (s : ℕ) where
  c : coords s
  side : sites s → ℕ
  P : Finset ℕ
  a : ℕ
  Y : Bad
  Q : ℕ
  M : ℕ
  R : ℕ
  fine : ℕ

namespace BoxSpec

def domain (H : BoxSpec s) := box H.M H.c H.side
def anchor (H : BoxSpec s) (S : Segment) (k : ℕ) : AnchorBox s :=
  ⟨useful S s k H.Y H.domain,H.c,H.side,H.Q,H.M,H.R,H.fine⟩

structure Sizing (H : BoxSpec s) (k : ℕ) : Prop where
  spos : 0 < s
  q : 2 ≤ H.Q
  growth : 200*(2^s)*bits s * (2*(2^s+3)) ≤ H.Q
  enough : 300*(2^s)*(2^s+3)*strideMax H.Q H.M H.R (bits s) ≤ copies k
  wide : ∀ i, 4 * dimension s * margin H.Q H.R (bits s) 1 ≤ H.side i
  thin : 0 < H.fine ∧ ∀ i, H.fine ≤ H.side i
  band : Band H.P H.M H.a H.side

structure Labels (H : BoxSpec s) (S : Segment) (k : ℕ)
    (f g : ℕ → ℤ → ℝ) (D B ε : ℝ) : Prop where
  one : 1 ≤ B
  large : B ≤ D
  error : 0 ≤ ε
  small : (all s).card * ε ≤ 1/2
  support : ∀ a < size s, ∀ x ∈ H.domain, f a (value S s a x) ≠ 0 →
    High (2^s) k (value S s a x).toNat
  primes : ∀ a < size s, ∀ x ∈ H.domain, 0 ≤ f a (value S s a x) ∧ f a (value S s a x) ≤ D
  model : ∀ a < size s, ∀ x ∈ H.domain, 0 ≤ g a (value S s a x) ∧ g a (value S s a x) ≤ B
  rough : Rough S s H.domain g H.P
  rare : ∀ a ∈ all s, size s ≤ a →
    (H.Y a).card * (D^8 * D^8) ≤ ε * H.side (U S s a)
  losses : Loss s (loss s) H.R D B ε

def Pairs (H : BoxSpec s) (S : Segment) (f g : ℕ → ℤ → ℝ) (D ε : ℝ) : Prop :=
  ∀ a < size s, Bilinear H.domain (U S s a) (V S s a)
    (fun x => f a (value S s a x) - g a (value S s a x)) (D^8) ε

variable {H : BoxSpec s}

theorem Sizing.side_pos (h : H.Sizing k) (i) : 0 < H.side i :=
  h.thin.1.trans_le (h.thin.2 i)

theorem Sizing.inhabited (h : H.Sizing k) : H.domain.Nonempty := by
  rw [← card_pos,domain,card_box h.band.modulus]
  exact prod_pos fun i _ => h.side_pos i

theorem Labels.estimates (hl : H.Labels S k f g D B ε) (h : H.Sizing k)
    (hp : H.Pairs S f g D ε) : Estimates S s k H.Y H.domain f g D B ε :=
  ⟨h.inhabited,hl.one,hl.large,hl.error,hl.small,hl.support,hl.primes,hl.model,hp,
    fun a ha ha' => rare_of_card h.band.modulus ha' (h.side_pos _) (hl.rare a ha ha')⟩

theorem Labels.ready (hl : H.Labels S k f g D B ε) (h : H.Sizing k)
    (hp : H.Pairs S f g D ε) : (H.anchor S k).Ready S k := by
  refine ⟨h.spos,h.q,h.band.modulus,h.growth,h.enough,?_,useful_subset,?_,h.wide,h.thin⟩
  · exact fun y hy => ⟨(useful_admits S s k H.Y H.domain y hy).1,fun _ _ _ _ => trivial⟩
  · have hd := (hl.estimates h hp).dense h.band hl.rough hl.losses
    rw [card_box h.band.modulus] at hd
    exact hd

/-- All shifted copies still have acceptable differences at both ends. -/
theorem boundary {C : (H.anchor S k).ChainFor S}
    {T : (H.anchor S k).Cell C} (hx : x ∈ T.points) (A : ℤ) (ω : Bits) :
    let z := vertices (diagram S s) C.weights (extendZero x) A ω
    z 0 - z 1 - 2 ∉ H.Y (size s) ∧
      z (6*2^s) - z (6*2^s+1) ∉ H.Y (size s+1) := by
  have hb := (Diagram.chain_transfer C (useful_admits S s k H.Y H.domain) (T.subset hx) A ω).2
  have hd : 0 < dimension s := by unfold dimension; omega
  exact ⟨(hb 0 hd 1 (by omega)).1 rfl rfl,
    (hb (6*2^s) (by omega) (6*2^s+1)
      (by omega)).2 rfl rfl⟩

end BoxSpec
end
end GN06.ColumnGraph
