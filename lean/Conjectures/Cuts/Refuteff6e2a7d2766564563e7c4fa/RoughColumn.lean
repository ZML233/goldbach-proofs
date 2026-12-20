import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ColumnDensity
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LineSieve

/-! Count the simultaneous rough labels by changing one vertex at a time.
Every trial on one progression forbids at most nine classes per prime.
The cardinality argument preserves the overwritten coordinate. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.EdgeTransfer GN06.Intersections GN06.GridStep Finset

noncomputable section
open scoped Classical

variable {s a M p e t N K : ℕ} {S : Segment} {c x : coords s} {n : sites s → ℕ}
  {i : sites s} {P : Finset ℕ} {I : Finset (sites s)} {Ω : Finset (coords s)}

def sampled (x : coords s) (i : sites s) (M : ℕ) (c : coords s) (t : ℕ) : coords s :=
  Function.update x i (c i + (M:ℤ)*t)

/-- Record just the distinct residues hit in this finite progression. -/
def blocked (S : Segment) (s M : ℕ) (x c : coords s) (i : sites s) (N p e : ℕ) :=
  ((range N).filter (fun t => (p:ℤ) ∣ value S s e (sampled x i M c t))).image (· % p)

def incident (S : Segment) (s : ℕ) (i : sites s) :=
  (range (size s)).filter (Touch (U S s) (V S s) i)

def forbidden (S : Segment) (s M : ℕ) (x c : coords s) (i : sites s) (N p : ℕ) :=
  (incident S s i).biUnion (blocked S s M x c i N p)

def clearAt (S : Segment) (s : ℕ) (P : Finset ℕ) (I : Finset (sites s)) (x : coords s) : Prop :=
  ∀ e < size s, U S s e ∈ I → V S s e ∈ I → ∀ p ∈ P, ¬ (p:ℤ) ∣ value S s e x

def cleared (S : Segment) (s : ℕ) (P : Finset ℕ) (I : Finset (sites s)) (Ω : Finset (coords s)) :=
  Ω.filter (clearAt S s P I)

def valid (P : Finset ℕ) (N : ℕ) (B : ℕ → Finset ℕ) :=
  (range N).filter (fun t => ∀ p ∈ P, t % p ∉ B p)

def Many (P : Finset ℕ) (N K : ℕ) : Prop :=
  ∀ B : ℕ → Finset ℕ, (∀ p ∈ P, B p ⊆ range p ∧ (B p).card ≤ 9) →
    N ≤ K * (valid P N B).card

theorem incident_card (S : Segment) (s : ℕ) (i : sites s) :
    (incident S s i).card ≤ 9 := by
  apply le_trans _ (degree_all S s i)
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.le_add_right _ 2)))

theorem value_diff (S : Segment) (x c : coords s) (M t t' : ℕ)
    (he : e < size s) (ht : Touch (U S s) (V S s) i e) :
    let a := value S s e (sampled x i M c t)
    let b := value S s e (sampled x i M c t')
    (↑(M*t') : ℤ) - ↑(M*t) = b-a ∨ (↑(M*t') : ℤ) - ↑(M*t) = a-b := by
  have ho : U S s e ≠ V S s e := (show U S s e < V S s e from (edge_ordered S s e).1).ne
  rcases ht with rfl | rfl
  · right
    simp only [value,he, ↓reduceIte, sampled,Function.update_self,Function.update_of_ne ho.symm,
      Nat.cast_mul]
    ring
  · left
    simp only [value,he, ↓reduceIte, sampled,Function.update_self,Function.update_of_ne ho,
      Nat.cast_mul]
    ring

theorem blocked_card (hp : p.Coprime M) (he : e ∈ incident S s i) :
    (blocked S s M x c i N p e).card ≤ 1 := by
  rw [card_le_one]
  intro r hr z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  obtain ⟨t',ht',rfl⟩ := mem_image.mp hz
  obtain ⟨he',hi⟩ := mem_filter.mp he
  have hv := (mem_filter.mp ht).2
  have hv' := (mem_filter.mp ht').2
  change t ≡ t' [MOD p]
  apply Nat.ModEq.cancel_left_of_coprime hp
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  rcases value_diff S x c M t t' (mem_range.mp he') hi with h|h
  · rw [h]
    exact dvd_sub hv' hv
  · rw [h]
    exact dvd_sub hv hv'

theorem forbidden_bounds (hp : p.Prime) (hd : ¬p ∣ M) :
    forbidden S s M x c i N p ⊆ range p ∧ (forbidden S s M x c i N p).card ≤ 9 := by
  constructor
  · intro v hv
    obtain ⟨e,_,hv⟩ := mem_biUnion.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  · apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => 1)
      (fun e he => blocked_card (x := x) (c := c) (N := N)
        (hp.coprime_iff_not_dvd.mpr hd) he)).trans
    simpa using incident_card S s i

theorem mem_sampled (hx : x ∈ box M c n) (ht : t < n i) :
    sampled x i M c t ∈ box M c n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases hj : j = i
  · subst j
    rw [sampled, Function.update_self]
    exact mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  · rw [sampled,Function.update_of_ne hj]
    exact Fintype.mem_piFinset.mp hx j

theorem clear_sampled (hx : clearAt S s P I x)
    (ht : t ∈ valid P N (forbidden S s M x c i N)) :
    clearAt S s P (insert i I) (sampled x i M c t) := by
  intro e he hu hv p hp hd
  by_cases h : Touch (U S s) (V S s) i e
  · apply (mem_filter.mp ht).2 p hp
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr he,h⟩,
      mem_image.mpr ⟨t,mem_filter.mpr ⟨(mem_filter.mp ht).1,hd⟩,rfl⟩⟩
  · rw [Touch,not_or] at h
    have hu' := (mem_insert.mp hu).resolve_left h.1
    have hv' := (mem_insert.mp hv).resolve_left h.2
    have heq : value S s e (sampled x i M c t) = value S s e x :=
      value_congr (Function.update_of_ne h.1 _ _) (Function.update_of_ne h.2 _ _)
    exact hx e he hu' hv' p hp (heq ▸ hd)


def record (i : sites s) (M : ℕ) (c : coords s) (z : (_x : coords s) × ℕ) :
    coords s × ℤ := (sampled z.1 i M c z.2,z.1 i)

theorem record_injective (i : sites s) (c : coords s) (hm : 0 < M) :
    Function.Injective (record i M c) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ he
  obtain ⟨hz,hi⟩ := Prod.mk.inj he
  change sampled x i M c t = sampled y i M c u at hz
  change x i = y i at hi
  have hxy : x = y := by
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · simpa only [sampled,Function.update_of_ne hj] using congrFun hz j
  have htu := congrFun hz i
  simp only [sampled,Function.update_self,add_right_inj] at htu
  have ht : t = u :=
    Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hm.ne') htu)
  rw [hxy,ht]

theorem add_vertex (hm : 0 < M) (hi : 0 < n i)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (h : Many P (n i) K) :
    (cleared S s P I (box M c n)).card ≤
      K * (cleared S s P (insert i I) (box M c n)).card := by
  let E := cleared S s P I (box M c n)
  let D := cleared S s P (insert i I) (box M c n)
  let B := fun x => valid P (n i) (forbidden S s M x c i (n i))
  have count (x : coords s) : n i ≤ K * (B x).card :=
    h _ (fun p h' => forbidden_bounds (hp p h').1 (hp p h').2)
  have hlow : E.card * n i ≤ K * (E.sigma (α := fun _ => ℕ) B).card := by
    rw [card_sigma,mul_sum]
    exact (sum_const_nat (s := E) (m := n i) (f := fun _ => n i) (fun _ _ => rfl)).symm.le.trans
      (sum_le_sum (fun x _ => count x))
  have hhigh : (E.sigma (α := fun _ => ℕ) B).card ≤ (D ×ˢ line M (c i) (n i)).card := by
    apply card_le_card_of_injOn (record i M c) _ (record_injective i c hm).injOn
    intro z hz
    obtain ⟨hx,ht⟩ := mem_sigma.mp hz
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have hv : z.2 < n i := mem_range.mp (mem_filter.mp ht).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_sampled hx hv,clear_sampled hg ht⟩,
      Fintype.mem_piFinset.mp hx i⟩
  rw [card_product,card_line hm] at hhigh
  have hr := hlow.trans (Nat.mul_le_mul_left K hhigh)
  rw [← Nat.mul_assoc] at hr
  exact Nat.le_of_mul_le_mul_right hr hi

theorem count_induced (hm : 0 < M) (hn : ∀ i, 0 < n i)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (h : ∀ i, Many P (n i) K) :
    (box M c n).card ≤ K^I.card * (cleared S s P I (box M c n)).card := by
  induction I using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    exact card_le_card fun x hx => mem_filter.mpr ⟨hx,fun _ _ h => False.elim (notMem_empty _ h)⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (add_vertex hm (hn i) hp (h i)))

variable {g f : ℕ → ℤ → ℝ} {Y : Bad} {k : ℕ} {D B ε : ℝ}

def Rough (S : Segment) (s : ℕ) (Ω : Finset (coords s)) (g : ℕ → ℤ → ℝ) (P : Finset ℕ) : Prop :=
  ∀ a < size s, ∀ x ∈ Ω, (∀ p ∈ P, ¬ (p:ℤ) ∣ value S s a x) → 1 ≤ g a (value S s a x)

theorem Estimates.main_lower (hb : Estimates S s k Y (box M c n) f g D B ε)
    (hm : 0 < M) (hn : ∀ i, 0 < n i)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (h : ∀ i, Many P (n i) K)
    (hr : Rough S s (box M c n) g P) :
    ((box M c n).card : ℝ) ≤ ↑(K ^ dimension s) *
      mass (box M c n) (all s) (reference S s g) := by
  let O := box M c n
  let T := cleared S s P univ O
  have hc : O.card ≤ K ^ dimension s * T.card := by
    simpa only [card_univ,sites,Fintype.card_fin] using
      count_induced (S := S) (c := c) (I := univ) hm hn hp h
  let w := fun x => ∏ a ∈ all s, reference S s g a x
  have hw (x) (hx : x ∈ T) : 1 ≤ w x := by
    obtain ⟨ho,hx⟩ := mem_filter.mp hx
    have hone : (1:ℝ) = ∏ _ ∈ all s, (1:ℝ) := prod_const_one.symm
    apply hone.le.trans
    apply prod_le_prod₀ (fun _ _ => zero_le_one)
    intro e _
    unfold reference
    split
    · rename_i he
      exact hr e he _ ho (hx e he (mem_univ _) (mem_univ _))
    · exact le_rfl
  have hpos (x) (hx : x ∈ O) (_ : x ∉ T) : 0 ≤ w x :=
    prod_nonneg (fun e he => (hb.comparison.model_bound e he x hx).1)
  have hsum : (T.card : ℝ) ≤ mass O (all s) (reference S s g) := by
    have hu : T ⊆ O := filter_subset ..
    have h1 : (∑ _ ∈ T, (1:ℝ)) ≤ ∑ x ∈ O, w x :=
      (sum_le_sum hw).trans (sum_le_sum_of_subset_of_nonneg hu hpos)
    rw [sum_const,nsmul_eq_mul,mul_one] at h1
    exact h1
  have hcast : (O.card : ℝ) ≤ ↑(K ^ dimension s) * (T.card : ℝ) := by exact_mod_cast hc
  exact hcast.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))


/-- Each vertex can lose a factor of at most 2^1450. This bound is
uniform in the interval lengths and in all the old offsets. -/
def loss (s : ℕ) := (2^1450 : ℕ) ^ dimension s

structure Band (P : Finset ℕ) (M a : ℕ) (n : sites s → ℕ) : Prop where
  modulus : 0 < M
  cutoff : 5 ≤ a
  length : ∀ i, 2^(3000000*a) ≤ n i
  primes : ∀ p ∈ P, p.Prime ∧ 2^a ≤ p ∧ p < 2^(1024*a)
  coprime : ∀ p ∈ P, ¬ p ∣ M

theorem Band.many (hb : Band P M a n) (i : sites s) : Many P (n i) (2^1450) :=
  fun W hw => LineSieve.lower_bound hb.cutoff (hb.length i) P W hb.primes hw

theorem Estimates.rough_lower (hb : Estimates S s k Y (box M c n) f g D B ε)
    (hc : Band P M a n) (hr : Rough S s (box M c n) g P) :
    ((box M c n).card : ℝ) ≤ (loss s : ℝ) *
      mass (box M c n) (all s) (reference S s g) :=
  hb.main_lower hc.modulus (fun i => (Nat.pow_pos (by decide)).trans_le (hc.length i))
    (fun p hp => ⟨(hc.primes p hp).1,hc.coprime p hp⟩) hc.many hr

theorem Estimates.dense {R : ℕ} (hb : Estimates S s k Y (box M c n) f g D B ε)
    (hc : Band P M a n) (hr : Rough S s (box M c n) g P)
    (hl : Loss s (loss s) R D B ε) :
    (box M c n).card ≤ R * (useful S s k Y (box M c n)).card :=
  hb.count hl (hb.rough_lower hc hr)

end
end GN06.ColumnGraph
