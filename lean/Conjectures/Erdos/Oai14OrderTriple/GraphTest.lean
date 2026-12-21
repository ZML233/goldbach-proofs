import Conjectures.Erdos.Oai14OrderTriple.Graph
import Conjectures.Erdos.Oai14OrderTriple.Matching2
import Conjectures.Erdos.Oai14OrderTriple.Polarized2

/-
SPDX-License-Identifier: Apache-2.0
A pivot payable at a given layer belongs to a block of strictly greater order.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)

open Sweep Matrix Jets
variable [DecidableEq P] {k : ℕ} {v : FinPlace K} {t : Channel P rank → ℝ}
    {j : Channel P rank}

include A in
lemma Adapted.paid (hp : Leads v τ (diff L) (order rank false) t j
    (fun i => k < slot q i)) : ∃ i, j = .inr i ∧ k < b i := by
  obtain ⟨c,hc,hr,ht⟩ := hp
  have hj : c j ≠ 0 := by
    intro e
    simp [e] at hc
  let f := algebraMap (𝓞 K) K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hn (l) : f (c l) ≠ 0 ↔ c l ≠ 0 := (map_ne_zero_iff f hf)
  obtain ⟨a,ha,he,hz⟩ := A.back k (fun p => f (c (.inl p))) (fun p h => by
    apply ht (.inl p)
    rw [diff_left]
    exact (hn _).mp h)
  have hy (i : BlockIndex rank) : f (c (.inr i)) = ∑ l, a l * A.M l i := by
    have h : (c ᵥ* diff L) (.inr i) = 0 := by
      by_contra h'
      exact Nat.not_lt_zero k (ht _ h')
    rw [diff_right,sub_eq_zero] at h
    rw [h,map_sum,he]
    simp only [map_mul]
    rfl
  have hu : a ≠ 0 := by
    intro h
    apply (hn j).mpr hj
    cases j with
    | inl p => exact congrFun (hz h) p
    | inr i => simp [hy,h]
  obtain ⟨i,hi,hm,hs⟩ := A.last _ hu
  have e : j = .inr i := by
    by_contra h
    rw [← hy,hn] at hm
    have hd := (hr _ (Ne.symm h) hm).1
    cases j with
    | inl p => exact (before P rank false _ _).not_ge hd.le
    | inr l => exact hd.not_ge (hs _ (by rw [← hy,hn]; exact hj))
  exact ⟨i,e,ha i hi⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Encoding packet orders and block orders on the same mesh.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tree OrderTriple.Tensor
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
variable {α : Type} [LinearOrder α] [Fintype α] {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {s : P → Fin (n+1)}
    {b : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel P rank → Prop}
    {v : FinPlace K} {X : Tensor.RowData K (Channel P rank)}
    {g : Rate} {d C : ℝ}

def symbols (rank : H → ℕ) (s : P → Fin (n+1)) : Channel P rank → Fin (n+1) :=
  Sum.elim s (fun _ => 0)

def counts (Y : ℕ → Pattern T K α) (s : P → Fin (n+1))
    (u : α) (τ : Gal(K/ℚ)) (p : P) : ℕ := layers Y (s p).val u τ

abbrev Organized (L : Forms K P rank) (z : K) (Y : ℕ → Pattern T K α)
    (s : P → Fin (n+1)) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :=
  ∀ u τ, Adapted L z τ (counts Y s u τ) (b u τ)

def assigned (G : Mesh α) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) (i : BlockIndex rank) :=
  ∑ u, ∑ τ, G.step u * b u τ i

def allocation (P : Type) (G : Mesh α) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :
    Channel P rank → ℝ := Sum.elim (fun _ => 0) (assigned G b)

omit [Fintype P] [Fintype H] [LinearOrder H] [DecidableEq P] [Fintype α] in
lemma active_iff (h : ∀ l, Y 0 l = ∅) (u) (τ) (k) (j : Channel P rank) :
    active Y (symbols rank s) u τ k j ↔ k < slot (counts Y s u τ) j := by
  cases j with
  | inl p => rfl
  | inr i => simp [active,symbols,layers,h,slot]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficient conditions for the calibrated rank, height and depth constraints.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {u w : H → ℝ} {U w₀ : ℝ} {F : Spectral.Flag}

structure Falling {J : Type} (r : J → ℕ) (d : J → ℝ) (U : ℝ) : Prop where
  ordered : ∀ i j, r i ≤ r j → d j ≤ d i
  bound : ∀ i, d i ∈ Set.Icc 0 U

lemma Tiers.falling (h : Tiers w₀ U u) (P : Type) [Fintype P] (rev : Bool)
    (x : BlockIndex rank → ℝ) (hx : ∀ i, 2*|x i| ≤ w₀)
    (hs : ∀ l (i j : N (rank l)),
      order (P:=P) rank rev (.inr ⟨l,i⟩) ≤ order (P:=P) rank rev (.inr ⟨l,j⟩) →
      x ⟨l,j⟩ ≤ x ⟨l,i⟩) :
    Falling (order (P:=P) rank rev) (Sum.elim (fun _ => U) (fun i => u i.1 + x i)) U := by
  have hr := h.range (P:=P) x (fun i => by linarith [hx i,h.pos])
  refine ⟨?_,hr⟩
  rintro (p|i) (q|j) h'
  · exact le_rfl
  · exact (hr (.inr j)).2
  · exact ((before P rank rev _ _).not_ge h').elim
  rcases lt_or_eq_of_le (block_le P rank rev h') with e|e
  · change u j.1 + x j ≤ u i.1 + x i
    linarith [h.gap i.1 j.1 e,hx i,hx j,neg_le_abs (x i),le_abs_self (x j)]
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  change i = j at e
  subst j
  exact add_le_add le_rfl (hs _ k l h')

lemma Tiers.untouched (h : Tiers w₀ U u) (P : Type) [Fintype P] (rank : H → ℕ) :
    Falling (order (P:=P) rank false) (heat U u) U := by
  simpa only [heat,Pi.zero_apply,add_zero] using h.falling (rank:=rank) P false 0
    (fun i => by simpa using h.pos.le) (fun _ _ _ _ => le_rfl)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Admissible temperatures for the two changes in the neutral comparison.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {u w : H → ℝ} {U w₀ : ℝ} {F : Spectral.Flag}

lemma Tiers.rebate (h : Tiers w₀ U u) (P : Type) [Fintype P] (rank : H → ℕ)
    (hw : ∀ i, 2*|w i| ≤ w₀) :
    Falling (order (P:=P) rank false) (heat U (u-w)) U := by
  simpa only [heat,Pi.sub_apply,sub_eq_add_neg] using
    h.falling (rank:=rank) P false (fun i => -w i.1)
      (fun _ => by rw [abs_neg]; apply hw) (fun _ _ _ _ => le_rfl)

lemma Tiers.adjust (h : Tiers w₀ U u) (P : Type) [Fintype P]
    (hf : ∀ i : BlockIndex rank, 2*|flagWeight F i.2| ≤ w₀) :
    Falling (order (P:=P) rank true) (tilted U u F) U := by
  apply h.falling P true (fun i => flagWeight F i.2) hf
  intro l i j he
  have hle : j ≤ i := le_of_not_gt fun e => (flip_strict P rank l e).not_ge he
  exact mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (show j.val ≤ i.val from hle)) le_rfl) F.w_nonneg

open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction
variable [DecidableEq P] {L : Forms K P rank}

structure Basis (L : Forms K P rank) (U : ℝ) (u : H → ℝ) (size : Channel P rank → ℝ)
    (X : Tensor.RowData K (Channel P rank)) : Prop where
  normal : Normal X
  mat : X.mat = diff L
  rank_eq : X.rank = order rank false
  depth : X.depth = heat U u
  width : X.size = size

structure Variant (L : Forms K P rank) (U : ℝ) (u : H → ℝ) (size : Channel P rank → ℝ)
    (F : Spectral.Flag) (X : Tensor.RowData K (Channel P rank)) : Prop where
  normal : Normal X
  mat : X.mat = flagged L F
  rank_eq : X.rank = order rank true
  depth : X.depth = tilted U u F
  width : X.size = size

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The primed outputs and their simultaneous reading as neutral tracks.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)

def scalarRow (B : Matrix (Channel P rank) (Channel P rank) (𝓞 K))
    (a : D) (i : Channel P rank) (x : Points V) (j : Fin q) :=
  Hall.form ((M ⊗ₖ B) (a,i)) (sample V x) j

def primed (a : D) (i : Channel P rank) (x : Points V) (j : Fin q) :=
  ∑ b, M a b * sample V x (b,i) j

def coords : Family K (floorEnv V) (D × Fin q) rank := fun h => {
  cut := .full I
  y k x i := primed V M k.1 (.inr ⟨h,i⟩) x k.2
  typed k := (sample_typed V).post
    (fun y i => ∑ b, M k.1 b * y (b,.inr ⟨h,i⟩) k.2)
  t k := d k.1 + u h }

omit [NumberField K] [DecidableEq P] [LinearOrder H] in
lemma scalarRow_eq (B : Matrix (Channel P rank) (Channel P rank) (𝓞 K))
    (a i x j) : scalarRow V M B a i x j = ∑ l, B i l * primed V M a l x j := by
  simp only [scalarRow,Hall.form,Finset.sum_apply,Fintype.sum_prod_type,
    kronecker_apply,Pi.smul_apply,smul_eq_mul,primed,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma coordinate (a i x j) :
    scalarRow V M (diff L) a (.inr i) x j = primed V M a (.inr i) x j := by
  simp [scalarRow_eq,Fintype.sum_sum_type,diff,Matrix.one_apply]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit flag and difference formulas after matrix priming.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)

lemma flagcoord (a h) (i : N (rank h)) (x j) :
    scalarRow V M (flagged L F) a (.inr ⟨h,i⟩) x j =
      ∑ l, ((rep (rank h) F.mat i l : ℤ) : 𝓞 K) * primed V M a (.inr ⟨h,l⟩) x j := by
  simp only [scalarRow_eq,Fintype.sum_sum_type,flagged,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,sum_const_zero,zero_add,
    Fintype.sum_sigma,flags]
  rw [sum_eq_single_of_mem h (mem_univ _)]
  · simp
  intro g _ hg
  refine sum_eq_zero fun j _ => ?_
  rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hg),zero_mul]

lemma diffcoord (a p x j) :
    scalarRow V M (diff L) a (.inl p) x j =
      primed V M a (.inl p) x j - ∑ i, L p i * primed V M a (.inr i) x j := by
  simp [scalarRow_eq,Fintype.sum_sum_type,diff,Matrix.one_apply,sub_eq_add_neg]

def probe (B : Matrix (Channel P rank) (Channel P rank) (𝓞 K))
    (a : D) (i : Channel P rank) (j : Fin q) : Tap K (floorEnv V) where
  cut := .full I
  x x := scalarRow V M B a i x j
  typed := ((sample_typed V).post (Hall.form ((M ⊗ₖ B) (a,i)))).post (fun y => y j)
  m := 0

def capture : Test K (floorEnv V) := orders V m s +
  ∑ a, ∑ p, ∑ j, Test.tap (probe V M (diff L) a (.inl p) j) (d a + U)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Separation of the common packet test from each family of block tests.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)

omit [NumberField K] in
lemma same_tap {X : Type} {A : Env X} {a b : Tap K A} (h : a.cut = b.cut) (i : a.x = b.x)
    (j : a.m = b.m) : a = b := by cases a; cases b; simp_all

lemma split_test (B : Matrix (Channel P rank) (Channel P rank) (𝓞 K))
    (hb : ∀ p, B (.inl p) = diff L (.inl p)) (t : BlockIndex rank → ℝ) :
    primeTest V M B m s d (Sum.elim (fun _ => U) t) =
      capture V M L m s U d + ∑ h, ∑ k : D × Fin q, ∑ i : N (rank h),
        Test.tap (probe V M B k.1 (.inr ⟨h,i⟩) k.2) (d k.1 + t ⟨h,i⟩) := by
  have he a p j : probe V M B a (.inl p) j = probe V M (diff L) a (.inl p) j := by
    refine same_tap rfl (funext fun x => ?_) rfl
    change scalarRow V M B a (.inl p) x j = scalarRow V M (diff L) a (.inl p) x j
    rw [scalarRow_eq,scalarRow_eq,hb]
  rw [primeTest,survey,recordRows,Fintype.sum_prod_type,capture,add_assoc]
  apply congrArg (_ + ·)
  change (∑ a, ∑ l, ∑ j, Test.tap (probe V M B a l j)
    (d a + Sum.elim (fun _ => U) t l)) = _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,he,sum_add_distrib,
    Fintype.sum_sigma,Fintype.sum_prod_type]
  apply congrArg (_ + ·)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Test identities for full, discounted, and flagged graph surveys.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)

lemma rebate_test (r : H → ℝ) :
    primeTest V M (diff L) m s d (heat U (u-r)) =
      capture V M L m s U d + (coords V M d u).taps r := by
  rw [heat,split_test V M L _ _ _ _ _ (fun _ => rfl)]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  refine congrArg₂ Test.tap ?_ ?_
  · exact same_tap rfl (funext fun x => coordinate V M L _ _ x _) rfl
  change d k.1 + (u h - r h) = d k.1 + u h - r h
  ring

lemma base_test :
    primeTest V M (diff L) m s d (heat U u) =
      capture V M L m s U d + (coords V M d u).taps 0 := by
  simpa only [sub_zero] using rebate_test V M L m s U d u 0

lemma flag_test :
    primeTest V M (flagged L F) m s d (tilted U u F) =
      capture V M L m s U d + (coords V M d u).flags F := by
  rw [tilted,split_test V M L m s U d (flagged L F) (fun p => by ext i; cases i <;> rfl)]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  refine congrArg₂ Test.tap ?_ ?_
  · exact same_tap rfl (funext fun x => flagcoord V M L F _ _ _ x _) rfl
  change d k.1 + (u h + flagWeight F i) = d k.1 + u h + flagWeight F i
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Clearing the coefficients giving each leading restriction, uniformly at almost all places.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)

open Jets Matrix

structure Exposes (L : Forms K P rank) (q : P → ℕ) (k : ℕ) {h : H}
    (x : N (rank h) → K) (v : FinPlace K) (τ : Gal(K/ℚ)) where
  d : 𝓞 K
  unit : ‖emb v τ (d:K)‖ = 1
  a : P → 𝓞 K
  valid : ∀ p, a p ≠ 0 → k ≤ q p
  above : ∀ j : BlockIndex rank, h < j.1 → (a ᵥ* L) j = 0
  row : ∀ j, (a ᵥ* L) ⟨h,j⟩ = d * (clearRow x).num j

include A in
lemma Adapted.exposes (h : H) (i : N (rank h)) (hi : 0 < b ⟨h,i⟩) :
    ∀ᶠ v : FinPlace K in cofinite,
      Nonempty (Exposes L q (b ⟨h,i⟩) (h:=h) (route (rank h) z τ i) v τ) := by
  let x := route (rank h) z τ i
  obtain ⟨c,hc,he⟩ := A.forward _ hi
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) (fun p => ((clearRow x).d:K)*c p)
  choose a ha using hd
  have hd' : (d.val : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  let f := algebraMap (𝓞 K) K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have eq (j) : f ((a ᵥ* L) j) = (d.val:K)*((clearRow x).d:K)*A.M ⟨h,i⟩ j := by
    rw [he,Finset.mul_sum]
    unfold vecMul dotProduct
    rw [map_sum]
    refine sum_congr rfl fun p _ => ?_
    have hp : f (a p) = (d.val:K)*(((clearRow x).d:K)*c p) := ha p
    rw [map_mul,hp,← mul_assoc,← mul_assoc]
  filter_upwards [Place.eventually_iff_fin.mp
    (Place.eventually_one ((map_ne_zero τ.symm).mpr hd'))] with v hv
  refine ⟨d.val,?_,a,?_,?_,?_⟩
  · have he' : ‖emb v τ (d.val:K)‖ = v.abv (τ.symm d.val) := by simp [emb_apply]
    exact he'.trans hv
  · intro p hp
    exact hc p fun e => hp (hf (by
      change (a p : K) = (0 : 𝓞 K)
      have he' : (a p:K) = (d.val:K)*(((clearRow x).d:K)*c p) := ha p
      simp [he',e]))
  · intro j hj
    apply hf
    rw [eq,A.block _ _ hj,mul_zero,map_zero]
  intro j
  apply hf
  rw [eq,A.diag,map_mul,mul_assoc]
  exact congrArg ((d.val : K) * ·) ((clearRow x).eqn j).symm

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Restrict a served jet and commute the packet linear combinations with priming.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement Matrix
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {A : Arc} {I : Sector} {τ : Gal(K/ℚ)} {k : ℕ} {t : ℝ}
  {L : Forms K P rank} {q : P → ℕ} {x : N (rank h) → K}
  {Y : BlockIndex rank → W.Val (fun _ => 𝓞 K)}
  {X : P → W.Val (fun _ => 𝓞 K)}

lemma lower_jet {a : ℕ} {y : W.Val (fun _ => 𝓞 K)}
    (hy : Serves W I A τ a n t y) (ha : a ≤ n) (hk : k ≤ a) :
    Serves W I A τ k n t y := by
  intro R b T hr hn m hm g hg hc
  exact (hy hr hn m hm g hg hc).mono (T.jet_incr I _ hk (by omega) g)

lemma combine_rows (L : Forms K P rank) (a : P → 𝓞 K)
    (Y : BlockIndex rank → W.Val (fun _ => 𝓞 K)) :
    (∑ p, a p • ∑ i, L p i • Y i) = ∑ i, (a ᵥ* L) i • Y i := by
  simp only [Finset.smul_sum,smul_smul,vecMul,dotProduct,Finset.sum_smul]
  rw [sum_comm]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The leading form becomes readable after subtracting the earlier blocks.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement Matrix
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {A : Arc} {I : Sector} {τ : Gal(K/ℚ)} {k : ℕ} {t : ℝ}
  {L : Forms K P rank} {q : P → ℕ} {x : N (rank h) → K}
  {Y : BlockIndex rank → W.Val (fun _ => 𝓞 K)}
  {X : P → W.Val (fun _ => 𝓞 K)}

variable [LinearOrder H]

lemma Exposes.serve (e : Exposes L q k x v τ) (hk : k ≤ n)
    (hs : ∀ p, k ≤ q p → Serves W I A τ k n t (∑ i, L p i • Y i))
    (hb : ∀ i : BlockIndex rank, i.1 < h → Serves W I A τ k n t (Y i))
    (ht : W.Typed I (Neutral.form x (fun i => Y ⟨h,i⟩)))
    (hz : W.At 0 (Neutral.form x (fun i => Y ⟨h,i⟩))) :
    Serves W I A τ k n t (Neutral.form x (fun i => Y ⟨h,i⟩)) := by
  let f (g : H) := ∑ j, (e.a ᵥ* L) ⟨g,j⟩ • Y ⟨g,j⟩
  have hy : Serves W I A τ k n t (∑ g, f g) := by
    have ha : Serves W I A τ k n t (∑ p, e.a p • ∑ i, L p i • Y i) :=
      Serves.combine fun p hp => hs p (e.valid p hp)
    rw [combine_rows,Fintype.sum_sigma] at ha
    exact ha
  have hf : Serves W I A τ k n t (∑ g ∈ univ.erase h, f g) := by
    refine Serves.sum _ _ fun g hg => Serves.sum _ _ fun i _ => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hg).1 with h'|h'
    · exact (hb ⟨g,i⟩ h').smul _
    rw [e.above ⟨g,i⟩ h',zero_smul]
    exact Serves.zero
  have he : f h = e.d • (Neutral.form x (fun i => Y ⟨h,i⟩)) := by
    funext l w
    simp only [f,Finset.sum_apply,e.row,Pi.smul_apply,smul_eq_mul,Neutral.form,
      Finset.mul_sum,mul_assoc]
  have ha := hy.sub hf
  rw [sum_erase_eq_sub (mem_univ h),sub_sub_cancel,he] at ha
  exact ha.cancel e.unit hk ht hz

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Every transformed coordinate is tapped at its assigned scaled temperature.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}

def watching (E : ScaledModel v κ) (W : World E.series)
    (z : W.Val (fun _ => Points V)) (r : ℝ) :=
  W.Sees (((capture V M L m s U d + (coords V M d u).taps 0).scale r).read E) z

lemma watching.row (hz : watching V M L m s U d u E W z r)
    (a : D) (i : Channel P rank) (j : Fin q) :
    W.At (up (r * (d a + heat U u i))) (fun l w => scalarRow V M (diff L) a i (z l w) j) := by
  unfold watching at hz
  have ha := hz.assigns
  rw [← base_test] at hz
  simp only [primeTest,survey,recordRows,literal,map_add,map_sum,Test.tap,Test.scale_run,
    Test.read_add,World.sees_sup,Test.read_sum,World.sees_finset_sup,Test.read_run,Cmd.read,
    Tap.sees_read,ha,true_and,mem_univ,forall_true_left] at hz
  exact (hz.2 (a,i) j).at_exact (ha.typed (.of_forall fun _ => (probe V M (diff L) a i j).typed))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A current packet jet at the difference temperature recovers the corresponding packet linear form.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}

variable {V M L m s U d u}
def vector (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (z : W.Val (fun _ => Points V)) (a : D) (j : Fin q) (i : BlockIndex rank) :
    W.Val (fun _ => 𝓞 K) := fun l w => primed V M a (.inr i) (z l w) j

lemma watching.served (hz : watching V M L m s U d u E W z r) (a : D) (j : Fin q)
    (i : Channel P rank) :
    Serves W I A τ k n (r * (d a + heat U u i))
      (fun l w => scalarRow V M (diff L) a i (z l w) j) := by
    refine Serves.of_at ?_ ?_
    · unfold watching at hz
      exact hz.assigns.typed (.of_forall fun _ => (probe V M (diff L) a i j).typed)
    exact watching.row V M L m s U d u hz a i j

lemma watching.packet (hz : watching V M L m s U d u E W z r) (a : D) (j : Fin q)
    (p : P) (hs : ∀ b, Serves W I A τ k n (r*(d a+U))
      (fun l w => sample V (z l w) (b,.inl p) j)) :
    Serves W I A τ k n (r*(d a+U)) (∑ i, L p i • vector V M z a j i) := by
  let X := fun b l w => sample V (z l w) (b,.inl p) j
  have hx : Serves W I A τ k n (r*(d a+U)) (∑ b, M a b • X b) :=
    Serves.combine fun b _ => hs b
  have he : (∑ b, M a b • X b) - (fun l w => scalarRow V M (diff L) a (.inl p) (z l w) j) =
      ∑ i, L p i • vector V M z a j i := by
    funext l w
    simp only [Pi.sub_apply,diffcoord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      vector,X,primed,sub_sub_cancel]
  rw [← he]
  exact hx.sub (hz.served a j (.inl p))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Combining current jets with the calibrated difference and preceding coordinate taps.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}

variable {V M L m s U d u}

lemma watching.block (hz : watching V M L m s U d u E W z r)
    (a : D) (j : Fin q) (i : BlockIndex rank) :
    Serves W I A τ k n (r*(d a+u i.1)) (vector V M z a j i) := by
  have h := hz.served (A:=A) (τ:=τ) (k:=k) (n:=n) a j (.inr i)
  simp only [coordinate] at h
  exact h

lemma watching.expose (hz : watching V M L m s U d u E W z r)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w)
    {c : P → ℕ} {x : N (rank h) → K} (e : Exposes L c k x v τ)
    (hr : 0 ≤ r) (hk : k ≤ n) (a : D) (j : Fin q)
    (hs : ∀ p, k ≤ c p → ∀ b, Serves W I A τ k n (r*(d a+U))
      (fun l w => sample V (z l w) (b,.inl p) j)) :
    Serves W I A τ k n (r*(d a+u h+1))
      (Neutral.form x ((coords V M d u h).signal z (a,j))) := by
  refine e.serve (Y:=vector V M z a j) hk ?_ ?_ ?_ ?_
  · intro p hp
    exact (hz.packet a j p (hs p hp)).mono
      (mul_le_mul_of_nonneg_left (by linarith [hg.bound h]) hr)
  · intro i hi
    exact (hz.block a j i).mono (mul_le_mul_of_nonneg_left (by linarith [hg.gap _ _ hi]) hr)
  · unfold watching at hz
    exact hz.assigns.typed (.of_forall fun _ =>
      ((coords V M d u h).typed (a,j)).post (fun y => ∑ i, (clearRow x).num i*y i))
  unfold watching at hz
  exact hz.assigns.zero.map (fun _ y => ∑ i, (clearRow x).num i*(coords V M d u h).y (a,j) y i)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A resonance band can select at most one cell of the packet mesh.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {m : ℕ} [NeZero m] {ρ : Gal(K/ℚ) →* (ZMod m)ˣ}
    {O : H → (ZMod m)ˣ → α → ℕ}
    {p : Nat.Primes} {D : Band} {v : FinPlace K}

def site (G : Mesh α) (l : ℝ) (j : α) := (G.part (l + G.first j) j).band

lemma site_le {i j : α} (h : i < j) : (site G l i).hi ≤ (site G l j).lo := by
  have hp : G.first i + G.step i ≤ G.first j :=
    prefix_order (fun t => (G.pos t).le) (mem_univ i) h
  change exp (l + G.first i + G.step i) ≤ exp (l + G.first j)
  exact exp_le_exp.mpr (by linarith)

lemma unique_site {i j : α} (hi : p ∈ denominators (site G l i) D)
    (hj : p ∈ denominators (site G l j) D) : i = j := by
  rw [mem_denominators] at hi hj
  have hp : (0:ℝ) ≤ p.val := Nat.cast_nonneg _
  rcases lt_trichotomy i j with h|h|h
  · have he := mul_le_mul_of_nonneg_left (site_le (G:=G) (l:=l) h) hp
    linarith [D.lt]
  · exact h
  have he := mul_le_mul_of_nonneg_left (site_le (G:=G) (l:=l) h) hp
  linarith [D.lt]

lemma single_pole (hr : R.band = site G l) {i : α} (hi : p ∈ denominators (site G l i) D) :
    R.level D p = R.order i := by
  rw [Layers.level,hr,sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
  intro j _ hj
  exact ite_eq_right fun he => hj (unique_site he hi)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Scalar orders depending on a cyclotomic quotient are selected by residue class.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {m : ℕ} [NeZero m] {ρ : Gal(K/ℚ) →* (ZMod m)ˣ}
    {O : H → (ZMod m)ˣ → α → ℕ}
    {p : Nat.Primes} {D : Band} {v : FinPlace K}

def rates (R : Layers α) (O : H → (ZMod m)ˣ → α → ℕ)
    (ρ : Gal(K/ℚ) →* (ZMod m)ˣ) (h : H) (σ : Gal(K/ℚ)) (a : (ZMod m)ˣ) : Layers α :=
  ⟨R.band,O h ((ρ σ)⁻¹*a)⟩

def countAt (rank : H → ℕ) (R : Layers α) (O : H → (ZMod m)ˣ → α → ℕ)
    (ρ : Gal(K/ℚ) →* (ZMod m)ˣ) (u : α) (τ : Gal(K/ℚ)) (i : BlockIndex rank) : ℕ :=
  O i.1 (ρ τ) u + i.2.val*R.order u

omit [LinearOrder α] in
lemma scalar_at (A : (ZMod m)ˣ → Layers α) (a : (ZMod m)ˣ) (ha : (a:ZMod m) = p.val) :
    Scalar.q A D p = (A a).level D p := by
  rw [Scalar.q,sum_eq_single_of_mem a (mem_univ _),Scalar.selected,ite_eq_left ha.symm]
  intro b _ hb
  exact ite_eq_right (fun h => hb (Units.ext (h.symm.trans ha.symm)))

lemma pole_site (hr : R.band = site G l) (R' : Layers α) (he : R'.band = R.band)
    (j : ℕ) (h : 0 < R'.level D p + j*R.level D p) :
    ∃ i, p ∈ denominators (site G l i) D := by
  by_contra! hn
  simp [Layers.level,he,hr,hn] at h

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
At resonance the charged order is exactly the order of the identified leading restriction.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {m : ℕ} [NeZero m] {ρ : Gal(K/ℚ) →* (ZMod m)ˣ}
    {O : H → (ZMod m)ˣ → α → ℕ}
    {p : Nat.Primes} {D : Band} {v : FinPlace K}

omit [Fintype H] in
lemma resonance (hr : R.band = site G l)
    (hv : (ρ (frob v):ZMod m) = v.resPrime.val)
    {σ τ : Gal(K/ℚ)} (he : σ*τ = frob v) {i : N (rank h)}
    (hi : 0 < Short.charge R (rates R O ρ h σ) D v.resPrime i) :
    ∃ u, v.resPrime ∈ denominators (site G l u) D ∧
      Short.charge R (rates R O ρ h σ) D v.resPrime i =
        countAt rank R O ρ u τ ⟨h,i⟩ := by
  rw [Short.charge,scalar_at _ _ hv] at hi ⊢
  obtain ⟨u,hu⟩ := pole_site hr (rates R O ρ h σ (ρ (frob v))) rfl i.val hi
  refine ⟨u,hu,?_⟩
  rw [single_pole (R:=rates R O ρ h σ (ρ (frob v))) hr hu,single_pole hr hu]
  simp [rates,countAt,← he]

omit [Fintype H] [LinearOrder α] in
lemma delta_eq (R : Layers α) (O : H → (ZMod m)ˣ → α → ℕ) (ρ : Gal(K/ℚ) →* (ZMod m)ˣ)
    (h : H) (n : ℕ) (σ : Gal(K/ℚ)) :
    delta R n (rates R O ρ h σ) = delta R n (fun a => ⟨R.band,O h a⟩) := by
  unfold Short.delta Scalar.mean
  rw [← Equiv.sum_comp (Equiv.mulLeft (ρ σ)⁻¹) (fun a => (Layers.mk R.band (O h a)).R)]
  rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A common cofinite set of places suffices for all levels and packet rows.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tree OrderTriple.Tensor
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
variable {α : Type} [LinearOrder α] [Fintype α] {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {s : P → Fin (n+1)}
    {b : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel P rank → Prop}
    {v : FinPlace K} {X : Tensor.RowData K (Channel P rank)}
    {g : Rate} {d C : ℝ}

omit [DecidableEq P] in
lemma exposes_all (A : Organized L z Y s b) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ u τ (h : H) (i : N (rank h)), 0 < b u τ ⟨h,i⟩ →
      Nonempty (Exposes L (counts Y s u τ) (b u τ ⟨h,i⟩)
        (h:=h) (route (rank h) z τ i) v τ) := by
  refine eventually_all.mpr fun u => eventually_all.mpr fun τ => eventually_all.mpr fun h =>
    eventually_all.mpr fun i => ?_
  by_cases he : 0 < b u τ ⟨h,i⟩
  · filter_upwards [(A u τ).exposes h i he] with v hv using fun _ => hv
  exact Eventually.of_forall fun _ h' => (he h').elim

omit [Fintype α] [LinearOrder H] [Fintype P] [Fintype H] [DecidableEq P] in
lemma count_limit (u : α) (τ : Gal(K/ℚ)) (p : P) :
    counts Y s u τ p ≤ Fintype.card T.Loc := layers_le

omit [DecidableEq P] [Fintype α] in
lemma order_limit (A : Organized L z Y s b) (u) (τ) (i : BlockIndex rank) :
    b u τ i ≤ Fintype.card T.Loc := by
  by_contra! h
  obtain ⟨a,ha,he⟩ := (A u τ).forward i (Nat.zero_lt_of_lt h)
  have hz (p) : a p = 0 := by
    by_contra hn
    exact h.not_ge ((ha p hn).trans layers_le)
  have he' := he i
  simp [hz] at he'

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The current supply condition and its use at one resonance.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

def Provides (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
    (Y : ℕ → Pattern T K α) (f : P → Fin (n+1)) (B : α → Arc) (κ : ℝ) : Prop :=
  ∀ ⦃v : FinPlace K⦄ ⦃r : ℝ⦄, 0 < r → r ≤ 1 →
    ∀ ⦃E : ScaledModel v κ⦄ ⦃W : World E.series⦄ ⦃z⦄,
      watching V M L m s U d u E W z r →
    ∀ t τ p, 0 < counts Y f t τ p → ∀ a b j,
      Serves W I (B t) τ (counts Y f t τ p) (Fintype.card T.Loc) (r*(d a+U))
        (fun l w => sample V (z l w) (b,.inl p) j)

omit [Fintype α] in
lemma Provides.get {B : α → Arc} (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w)
    (hr : 0 < r) (hr' : r ≤ 1) (hz : watching V M L m s U d u E W z r)
    {t : α} {x : N (rank h) → K} (hk : 0 < k) (hk' : k ≤ Fintype.card T.Loc)
    (he : Exposes L (counts Y f t τ) k x v τ) (j : D × Fin q) :
    Feed W I τ k (folded v κ 0 (B t)) (r*((coords V M d u h).t j+1))
      (Neutral.form x ((coords V M d u h).signal z j)) := by
  have ha := hz.expose (A:=B t) hg hw he hr.le hk' j.1 j.2
    (fun p hp b => lower_jet (hs hr hr' hz t τ p (hk.trans_le hp) j.1 b j.2) (count_limit t τ p) hp)
  exact ⟨2*Fintype.card T.Loc,fun _ _ _ ht hn => ha ht hn 0 (Nat.zero_le _)⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Reading the graph test at any scale supplies all scaled panel watches.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}

variable {V M L m s U d u}

lemma watching.watch (hz : watching V M L m s U d u E W z r) (i) :
    W.Sees (((V i).watch.scale r).read E) (fun j w => z j w i) := by
  unfold watching at hz
  rw [capture,map_add,map_add,Test.read_add,Test.read_add,World.sees_sup,
    World.sees_sup] at hz
  have ha := hz.1.1
  have he : (orders V m s).scale r = pool V (fun j => ((V j).prior m s).scale r) := by
    simp only [Hall.orders,Hall.pool,map_sum,Test.pull_scale]
  rw [he,pool_read] at ha
  have hi := sees_gather.mp ha i
  rw [Panel.prior,map_add,Test.read_add,World.sees_sup] at hi
  exact hi.1

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Scale-compatible readout for the marked leaves of a crate.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)
omit [NeZero q]
open ProbeCalculus OrderTriple.Graph
variable {κ : ℝ} {Z' : ScaledModel v₀ κ} {W' : World Z'.series} {c₀ : Fin ν}

lemma provides_scaled (hk : 0 < κ) (pr : Profiles) (c : Crate b U H) {r : ℝ}
    {x : W'.Val (fun _ => c.panel.X)} (hx : W'.Sees ((c.panel.watch.scale r).read Z') x)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    {σ : Gal(K/ℚ)} {k : ℕ} (hk' : k ≤ Fintype.card T.Loc)
    (y : T.Loc → ℕ) (hy : (∑ i, y i) = k)
    (hc : ∀ i, CheckMark (c.M i) σ (U.needs E.band i) (y i))
    (j : Fin q) :
    Serves W' I E σ k (Fintype.card T.Loc) (r*t) (fun u w => c.panel.out (x u w) j) := by
  intro P' b' G' hg hn m hm
  subst k
  apply given_of_glows hk _ j
  exact b.exhibit_jet U c.X c.ok pr (x:=x) hg hm y (le_trans (Nat.mul_le_mul_left _ hk') hn)
    hc hr le_rfl (mul_nonneg hr ht) (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left he hr) hx

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
All positive layers of the current symbol are supplied by the corresponding panel.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)
open ProbeCalculus OrderTriple.Graph
variable {κ : ℝ} {Z' : ScaledModel v₀ κ} {W' : World Z'.series} {c₀ : Fin ν}

variable {V} (R : Ladder V)

lemma supply_current (hk : 0 < κ) (pr : Profiles) (hl : l < m₀)
    (hη : 0 ≤ η) (hd : 3*T.height*η ≤ 2*τ) (w : ℕ → Pick ν n)
    {i : Fin (n+1)} (hw : w l = (c₀,i)) {r : ℝ}
    {x : W'.Val (fun _ => (R.unit (l+1) w o).panel.X)}
    (hx : W'.Sees ((((R.unit (l+1) w o).panel.watch).scale r).read Z') x)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    {u : α} {σ : Gal(K/ℚ)} (ho : 0 < layers Y i.val u σ)
    (j : Fin q) :
    Serves W' I (V.live l c₀ u) σ (layers Y i.val u σ) (Fintype.card T.Loc) (r*t)
      (fun a b => (R.unit (l+1) w o).panel.out (x a b) j) := by
  have hm : V.marked l (w l) (V.live l c₀ u) σ (layers Y i.val u σ-1) := by
    rw [hw]
    exact V.live_marked i (by omega)
  obtain ⟨y,hy,hc⟩ := V.supply_marks w (R.rich o) (min_le_right (l+1) m₀)
    (show l < min (l+1) m₀ by omega) hm hη hd
  exact provides_scaled hk pr (R.unit (l+1) w o) hx hr ht he layers_le y
    (hy.trans (Nat.sub_add_cancel ho)) hc j

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Dilation taking the actual current arcs to the nominal mesh in zero shift.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)
omit [NeZero q]
open ProbeCalculus OrderTriple.Graph
variable {κ : ℝ} {Z' : ScaledModel v₀ κ} {W' : World Z'.series} {c₀ : Fin ν}

def graphDilation (l : ℕ) (i : Fin ν) (z : ℝ) :=
  exp (Z.anchor (blocks T K α n ν (V.level l) + i.val)-z)

lemma dilation_folds (l : ℕ) (i : Fin ν) (z : ℝ) (v : FinPlace K) (t : α) :
    folded v (V.graphDilation l i z) 0 (V.live l i t) = site G z t := by
  have hk : 0 < V.graphDilation l i z := exp_pos _
  rw [folded,log_freq v hk,Nat.cast_zero,zero_mul,add_zero,graphDilation,log_exp,site,live]
  apply congrArg Arc.band
  unfold Arc.shift Mesh.part
  simp only
  congr 1
  ring

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Purity of the common difference test and its exact debt formula.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

lemma pure_capture (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (hp : ∀ i, (V i).watch.Pure) :
    (capture V M L m s U d).Pure := by
  have hy : (primeTest V M (diff L) m s d (heat U 0)).Pure :=
    pure_survey hp
  rw [base_test,Test.Pure,Test.all_add] at hy
  exact hy.1

variable (V M L m s U d u)

def loss (κ : ℝ) (C : PriceSystem K) (v : FinPlace K) (F : Spectral.Flag) :=
  C.C.cost (primeTest V M (diff L) m s d (heat U u)) -
    (C.W v κ).cost (primeTest V M (flagged L F) m s d (tilted U u F))

def discounted (C : PriceSystem K) (b : H → ℝ) :=
  C.C.cost (primeTest V M (diff L) m s d (heat U (u-b))) -
    C.C.cost (primeTest V M (diff L) m s d (heat U u))

lemma debt_eq (κ : ℝ) (C : PriceSystem K) (F : FinPlace K → Spectral.Flag)
    (S : Finset (FinPlace K)) :
    (coords V M d u).debt κ C (capture V M L m s U d) F S =
      ∑ v ∈ S, v.place.weight * loss V M L m s U d u κ C v (F v) := by
  simp only [Family.debt,loss,base_test,flag_test]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The field, point, and finite balanced flag data used throughout the graph comparison.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Mass
structure Endowment (K : Type) [Field K] [NumberField K] where
  cover : Cover
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.Ready y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : Balanced cover f w

namespace Endowment
variable (E : Endowment K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end Endowment

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A mesh, a common symmetric order profile, and scalar offsets on a cyclotomic quotient.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : Endowment K}

structure Tariff (E : Endowment K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.R E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residue : Gal(K/ℚ) →* (ZMod m)ˣ
  law : ∀ᶠ v : FinPlace K in cofinite, (residue (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace Tariff
variable (a : Tariff E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residue
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_pos _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residue h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end Tariff

end OrderTriple.Graph
end
