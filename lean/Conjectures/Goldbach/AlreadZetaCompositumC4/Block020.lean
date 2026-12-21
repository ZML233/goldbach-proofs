import Conjectures.Goldbach.AlreadZetaCompositumC4.Block019
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block015
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block017
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block016
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013

section FileRieszLeaves
/-!
SPDX-License-Identifier: Apache-2.0

# 逐叶比较，包括只在远端有支撑的空白叶子

同一行中每片叶子有自己的高段。选中的叶子在低段使用同一标记，
其余叶子的低段为空。只有在补段退出后，才以基数把该行合成一项。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open NumberField Filter
open scoped Topology Classical

variable {G : Type}

/-- 补段支持。 -/
structure Cap (G : Type) where
  n : ℕ
  bands : Fin n → Band G

def Cap.attach (v : Cap G) (d : Packet G) (b : Prop) [Decidable b] : Packet G :=
  if b then ⟨d.size,v.n,d.low,v.bands⟩ else ⟨0,v.n,Fin.elim0,v.bands⟩

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem Reading.empty (a : Reading M) (x : ℝ) (u : Fin 0 → Band Gal(M/ℚ)) :
    a.W x u = 0 := by
  have he : boost 0 u = u := funext fun i => Fin.elim0 i
  have h := a.W_boost x 0 u
  simpa only [he,zero_pow (by decide : 2 ≠ 0),zero_mul] using h

theorem Cap.low (a : Reading M) (x : ℝ) (v : Cap Gal(M/ℚ)) (d : Packet Gal(M/ℚ)) (b : Prop) [Decidable b] :
    a.W x (v.attach d b).low = if b then a.W x d.low else 0 := by
  let F := fun d : Packet Gal(M/ℚ) => a.W x d.low
  change F (v.attach d b) = _
  unfold attach
  by_cases h : b
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    exact a.empty x Fin.elim0

namespace Trial

variable (s : Trial Gal(M/ℚ)) (a : Reading M) {τ : Type} [Fintype τ]
variable (act : Fin s.rows → Finset τ) (v : Fin s.rows → τ → Cap Gal(M/ℚ))

def lift (i : Fin s.rows) (l : τ) := (v i l).attach (s.leaf i) (l ∈ act i)

def gross (x : ℝ) :=
  (∑ h, a.J x ((s.out h).atScale x)) -
    (∑ i, a.J x ((s.input i).atScale x)) -
    s.Z * ∑ i, ∑ l, a.W x ((s.lift act v i l).atScale x)

theorem count_low (x : ℝ) (h : ∀ i, s.weight i = ((act i).card:ℝ)) (i : Fin s.rows) :
    ∑ l, a.W x (s.lift act v i l).low = s.weight i * a.W x (s.leaf i).low := by
  calc
    _ = ∑ l : τ, if l ∈ act i then a.W x (s.leaf i).low else 0 :=
      Finset.sum_congr rfl fun l _ => Cap.low a x (v i l) (s.leaf i) (l ∈ act i)
    _ = _ := by
      rw [← Finset.sum_filter,h i]
      simp [nsmul_eq_mul]

theorem blanks_exit (h : ∀ i, s.weight i = ((act i).card:ℝ)) :
    Tendsto (fun x => s.completed a x - s.gross a act v x) atTop (𝓝 0) := by
  have l := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      a.W_exit (s.lift act v i j).low (s.lift act v i j).high
  have w := tendsto_finsetSum Finset.univ fun i _ =>
    (a.W_exit (s.leaf i).low (s.leaf i).high).const_mul (s.weight i)
  have t := (l.sub w).const_mul s.Z
  simp only [Finset.sum_const_zero,mul_zero,sub_zero] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  simp only [mul_sub,Finset.sum_sub_distrib,s.count_low a act v x h]
  simp only [completed,gross,Packet.atScale]
  ring

/-- 补全后按整张叶表比较，保留每片叶子的实际高段。 -/
theorem whole (h : ∀ i, s.weight i = ((act i).card:ℝ))
    (hc : s.Conserved) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {E B : ℝ} (he : Tendsto e atTop (𝓝 E))
    (hg : ∃ᶠ j : ℕ in atTop, s.gross a act v ((p:ℝ)^j) ≤ e j)
    (hb : ∀ᶠ j : ℕ in atTop, s.valuation a ((p:ℝ)^j) ≤ B) :
    s.charge a ≤ B + E := by
  have ht := (s.blanks_exit a act v h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p))
  have hs := he.add ht
  rw [add_zero] at hs
  refine s.settle a hc hp hs (hg.mono ?_) hb
  intro j hj
  change s.completed a ((p:ℝ)^j) ≤
    e j + (s.completed a ((p:ℝ)^j) - s.gross a act v ((p:ℝ)^j))
  linarith only [hj]

omit [IsGalois ℚ M] in
/-- 实际叶子数给出所有系数的正确符号。 -/
theorem weights (h : ∀ i, s.weight i = ((act i).card:ℝ))
    (hZ : s.Z = (Fintype.card τ:ℝ)) (i : Fin s.rows) :
    s.weight i ∈ Set.Icc 0 s.Z := by
  rw [h i,hZ]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩

end Trial
end Goldbach.Cubic.Period
end
end FileRieszLeaves

section FileArchCopiesMasks
/-!
For a binary digit with multiplicity q, use precisely the first q positions
of Fin z. This fixes the relative order of the masks for all comparisons.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch

variable {z p q : ℕ} {x y : ℝ}

def initial (z q : ℕ) : Finset (Fin z) := univ.filter (fun l => l.val < q)

theorem mem_initial (l : Fin z) : l ∈ initial z q ↔ l.val < q := by
  simp only [initial,mem_filter,mem_univ,true_and]

theorem initial_mono (hp : p ≤ q) : initial z p ⊆ initial z q :=
  fun l hl => (mem_initial l).mpr (((mem_initial l).mp hl).trans_le hp)

theorem initial_full (z : ℕ) : initial z z = univ := by
  ext l
  simp only [mem_initial,mem_univ,iff_true]
  exact l.isLt

theorem initial_card (hq : q ≤ z) : (initial z q).card = q := by
  let f : Fin q ↪ Fin z :=
    ⟨fun i => ⟨i.val,i.isLt.trans_le hq⟩, fun _ _ h => Fin.ext (congrArg (fun l : Fin z => l.val) h)⟩
  have he : initial z q = univ.map f := by
    ext l
    rw [mem_initial,mem_map]
    constructor
    · intro hl
      exact ⟨⟨l.val,hl⟩,mem_univ _,Fin.ext rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact i.isLt
  rw [he,card_map,card_univ,Fintype.card_fin]

def mask (z q : ℕ) (x : ℝ) : Finset (Fin z) :=
  if x = 1 then initial z q else ∅

def bit (s : Finset (Fin z)) (l : Fin z) : ℝ := if l ∈ s then 1 else 0

theorem sum_bit (s : Finset (Fin z)) : (∑ l, bit s l) = (s.card:ℝ) := by
  unfold bit
  rw [← Finset.sum_filter]
  have he : univ.filter (fun l => l ∈ s) = s := by ext l; simp
  rw [he,sum_const,nsmul_eq_mul,mul_one]

theorem mem_mask (l : Fin z) : l ∈ mask z q x ↔ l.val < q ∧ x = 1 := by
  by_cases h : x = 1 <;> simp [mask,h,mem_initial]

theorem mask_threshold (hx : x = 0 ∨ x = 1) (l : Fin z) :
    l ∈ mask z q x ↔ (l.val:ℝ) + 1 ≤ (q:ℝ)*x := by
  rw [mem_mask]
  rcases hx with rfl|rfl
  · rw [mul_zero]
    have hp : 0 < (l.val:ℝ) + 1 := by positivity
    simp [hp.not_ge]
  · rw [mul_one,and_iff_left (rfl : (1:ℝ) = 1)]
    exact_mod_cast (show l.val < q ↔ l.val+1 ≤ q from Iff.rfl)

theorem mask_card (hq : q ≤ z) (hx : x = 0 ∨ x = 1) :
    ((mask z q x).card:ℝ) = (q:ℝ) * x := by
  rcases hx with rfl|rfl <;> simp [mask,initial_card hq]

theorem mask_bit (hx : x = 0 ∨ x = 1) (l : Fin z) :
    bit (mask z q x) l = if l.val < q then x else 0 := by
  rcases hx with rfl|rfl <;> by_cases hl : l.val < q <;> simp [bit,mem_mask,hl]

theorem mask_inter (z : ℕ) (hp : p ≤ q) (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) (hxy : x ≤ y) :
    mask z q x ∩ mask z p y = mask z p x := by
  rcases hx with rfl|rfl
  · simp [mask]
  have he : y = 1 := by rcases hy with h|h <;> linarith
  rw [he]
  simp only [mask]
  exact Finset.inter_eq_right.mpr (initial_mono hp)

theorem mask_union_card (hq : q ≤ z) (hp : p ≤ q) (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) (hxy : x ≤ y) :
    ((mask z q x ∪ mask z p y).card:ℝ) =
      ((q:ℝ) - (p:ℝ)) * x + (p:ℝ) * y := by
  have he := congrArg (fun a : ℕ => (a:ℝ)) (card_union_add_card_inter (mask z q x) (mask z p y))
  rw [mask_inter z hp hx hy hxy] at he
  simp only [Nat.cast_add,mask_card hq hx,mask_card (hp.trans hq) hx,
    mask_card (hp.trans hq) hy] at he
  linarith only [he]

/-- A saved maximum uses the whole digit for the first p positions,
then the smaller support alone up to position q. -/
theorem union_bit (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) (hxy : x ≤ y) (l : Fin z) :
    bit (mask z q x ∪ mask z p y) l =
      if l.val < p then y else if l.val < q then x else 0 := by
  by_cases hl : l.val < p
  · rw [ite_eq_left hl]
    rcases hy with rfl|rfl
    · have he : x = 0 := by rcases hx with h|h <;> linarith
      simp [bit,mem_mask,he]
    · simp [bit,mem_mask,hl]
  · rw [ite_eq_right hl]
    have hn : l ∉ mask z p y := fun h => hl ((mem_mask l).mp h).1
    rw [← mask_bit hx l]
    by_cases hq : l ∈ mask z q x <;> simp [bit,hq,hn]

/-- Ordered pairs of positions with the first selected and the second absent. -/
def splitPairs (s : Finset (Fin z)) : Finset (Fin z × Fin z) :=
  s ×ˢ (univ \ s)

theorem splitPairs_card (s : Finset (Fin z)) :
    (splitPairs s).card = s.card * (z - s.card) := by
  rw [splitPairs,card_product,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]

theorem initial_pairs (hq : q ≤ z) :
    (splitPairs (initial z q)).card = q * (z-q) := by
  rw [splitPairs_card,initial_card hq]

theorem mask_pairs (hq : q ≤ z) (hx : x = 0 ∨ x = 1) :
    ((splitPairs (mask z q x)).card:ℝ) = ((q * (z-q) : ℕ):ℝ) * x := by
  rcases hx with rfl|rfl
  · simp [mask,splitPairs_card]
  · simp [mask,initial_pairs hq]

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesMasks

section FileArchActual
/-!
The comparison run on the actual truncated carry, including the averaged
bound on the archimedean excess. No tail, separation assumption or
cardinality estimate is supplied by the caller.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Carry
open Far Dyadic

variable {G : Type*} {M m J : ℕ}

namespace Input
variable [Fact M.Prime] (P : Input G M)

/-- Run the minimum on the numerical carry itself. -/
def live (P : Input G M) (a : ℕ → ℝ) (g : G) (u : ℝ) : ℕ → ℝ
  | 0 => a 0 * readBand P.S g u
  | k+1 => min (live P a g u k) (a (k+1) * P.digit g u)

def saved (a : ℕ → ℝ) (g : G) (u : ℝ) (k : ℕ) :=
  max (P.live a g u k) (a (k+1) * P.digit g u)

variable [Fintype G]

theorem packet (a : ℝ) (g : G) (u : ℝ) :
    profile (node P.S P.table.band a a) g u = a * P.digit g u := by
  rw [P.node_profile,sub_self,zero_mul,zero_add]

theorem live_eq (a : ℕ → ℝ) (g : G) (u : ℝ) (k : ℕ) :
    P.live a g u k = keep P.S P.table.band a g u k := by
  induction k with
  | zero => rw [live,keep,profile_times,profile_single]
  | succ k ih => rw [live,keep,ih,P.packet]

theorem saved_eq (a : ℕ → ℝ) (g : G) (u : ℝ) (k : ℕ) :
    P.saved a g u k = store P.S P.table.band a g u k := by
  rw [saved,store,P.live_eq,P.packet]

theorem live_value {a : ℕ → ℝ} (ha : Descending J a) (g : G) (u : ℝ)
    {k : ℕ} (hk : k ≤ J) :
    P.live a g u k = a k * readBand P.S g u := by
  rw [P.live_eq,keep_eq P.small P.table.thin P.same ha g u hk,profile_times,profile_single]

theorem saved_value {a : ℕ → ℝ} (ha : Descending J a) (g : G) (u : ℝ)
    {k : ℕ} (hk : k < J) :
    P.saved a g u k = a (k+1) * P.digit g u + (a k-a (k+1)) * readBand P.S g u := by
  rw [P.saved_eq,(store_eq P.small P.table.thin P.same ha g u hk).2,P.packet]

theorem saved_level {Z w : ℝ} (hj : 0 < J) (hw : 0 ≤ w) (hz : w ≤ Z)
    (g : G) (u : ℝ) {k : ℕ} (hk : k < J) :
    P.saved (level Z w J) g u k =
      level Z w J (k+1) * P.digit g u + (Z-w)/J * readBand P.S g u := by
  rw [P.saved_value (level_descending hj hw hz) g u hk,level_step]

end Input

/-- The tags may vary with the lift. Each target label has its own
normalization of the cyclotomic residue. The cutoff X is shared. -/
structure Row (G : Type*) (M m : ℕ) where
  t : ℕ → G
  r : ℕ → ℝ
  cuts : Cuts m r
  X : ℝ
  large : 7 ≤ M
  cut : ∀ i : Fin m, (steps t r cuts i).hi ≤ X
  j : Fin m → G → (ZMod M)ˣ
  principal : ∀ i, j i (t i.val) = 1

namespace Row

variable (R : Row G M m)

def piece (i : Fin m) : Band G := unitBand (steps R.t R.r R.cuts i)

theorem lower (i : Fin m) : (2:ℝ)^i.val ≤ (R.piece i).lo :=
  step_lower R.t R.r R.cuts i

theorem small (i : Fin m) : Small (M:ℝ) (R.piece i) :=
  step_small R.t R.r R.cuts (by exact_mod_cast R.large) i

def input (i : Fin m) : Input G M where
  S := R.piece i
  j := R.j i
  X := R.X
  setup := ⟨R.large,(R.piece i).pos,(R.piece i).ordered,(R.small i).short,R.cut i⟩
  unit := rfl
  principal := R.principal i

variable [Fact M.Prime] [Fintype G] [Group G]

abbrev Tail (i : Fin m) := (R.input i).table.Index

def tail (i : Fin m) : R.Tail i → Band G := (R.input i).table.band

/-- The maximum of the surviving minima is the desired dyadic test. -/
theorem run {L H : ℝ} (hj : 0 < J) (hl : 0 ≤ L)
    (hh : ∀ i : Fin m, height i.val ≤ H) (g : G) (u : ℝ) :
    univ.fold max 0 (fun i : Fin m => (R.input i).live
      (level (L*H) (L*height i.val) J) g u J) =
      L * profile (steps R.t R.r R.cuts) g u := by
  simp only [Input.live_eq]
  exact run_steps R.t R.r R.cuts (κ := R.Tail) R.tail
    (M := (M:ℝ)) (by exact_mod_cast R.large) (fun i => (R.input i).table.thin)
    (fun i => (R.input i).same) hj hl hh g u

variable {τ : Type*} (c : τ → G)

theorem remote (hc : ∀ i k, R.j i (c k * R.t i.val) = -1) (i : Fin m) :
    Remote c (M:ℝ) (R.piece i) (R.tail i) :=
  (R.input i).remote c (hc i)

variable [Fintype τ] [Nonempty τ] (hc : ∀ k, c k*c k = 1)
variable {β : Type*} [Fintype β] [Nonempty β]

/-- Uniform in the cutoff, number of lifts, number of blocks and size of G.
The only label conditions are principal and opposite residues. -/
theorem normalized (rows : β → Row G M m)
    (hneg : ∀ b i k, (rows b).j i (c k * (rows b).t i.val) = -1)
    (D : ℝ) {L H : ℝ} (hl : 0 < L) (hj : 0 < J)
    (hh : ∀ i : Fin m, height i.val ≤ H) :
    (∑ b, excess c hc D (rows b).piece (rows b).tail J (L*H)
      (fun i => L*height i.val)) / (Fintype.card β * L^2) ≤ (5/2)*H^2/((M:ℝ)-1) := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine normalized_excess c hc (κ' := fun b => (rows b).Tail) D hl
    (by exact_mod_cast (rows b₀).large) (fun b => (rows b).piece) (fun b => (rows b).tail)
    (fun b => (rows b).remote c (hneg b)) (fun b => (rows b).lower) hj ?_
  intro i
  exact ⟨mul_nonneg hl.le (by unfold height; positivity),
    mul_le_mul_of_nonneg_left (hh i) hl.le⟩

end Row
end Goldbach.Cubic.Period.Arch.Carry
end
end FileArchActual

section FileArchCopiesPackets
/-!
Finite positions for a single real carry input. An intersection keeps the
next live minimum; a union stores the maximum. On the small band the
maximum has the old height, and elsewhere the incoming digit has the new
height. These statements hold at each frequency, including jumps.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Far (node times profile readBand single level level_descending store_eq)

variable {G : Type*} {M m : ℕ} (P : Carry.Input G M) (J : ℕ) (b : Fin m)

theorem gap_div (hj : 0 < J) : (Z J m - Zi J b) / J = gap b := by
  rw [total_gap,Nat.mul_div_cancel_left _ hj]

theorem a_quotient (hj : 0 < J) {k : ℕ} (hk : k ≤ J) :
    a J b k = Z J m - k * ((Z J m - Zi J b) / J) := by
  rw [gap_div J b hj]
  have h := spent b hk
  omega

def gate {z : ℕ} (q : ℕ) (l : Fin z) : ℝ := if l.val < q then 1 else 0

theorem gate_total {z q : ℕ} (hq : q ≤ z) :
    (∑ l : Fin z, gate q l) = (q:ℝ) := by
  have h (l : Fin z) : gate q l = bit (initial z q) l := by
    by_cases hl : l.val < q <;> simp [gate,bit,mem_initial,hl]
  simp_rw [h]
  rw [sum_bit,initial_card hq]

theorem gate_cross {z q : ℕ} (hq : q ≤ z) (x y : ℝ) :
    (∑ l : Fin z, gate q l * x * (gate q l * y)) = (q:ℝ)*x*y := by
  rw [← gate_total hq]
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l.val < q <;> simp [gate,hl]

theorem band_binary (g : G) (x : ℝ) :
    readBand P.S g x = 0 ∨ readBand P.S g x = 1 := by
  rw [readBand,P.unit]
  split <;> simp

def coreMask (g : G) (x : ℝ) (k : ℕ) :=
  mask (Z J m) (a J b k) (readBand P.S g x)

variable [Fact M.Prime]

def rowMask (g : G) (x : ℝ) (k : ℕ) :=
  mask (Z J m) (a J b (k+1)) (P.digit g x)

def runMask (P : Carry.Input G M) (J : ℕ) (b : Fin m) (g : G) (x : ℝ) :
    ℕ → Finset (Fin (Z J m))
  | 0 => coreMask P J b g x 0
  | k+1 => runMask P J b g x k ∩ rowMask P J b g x k

def savedMask (g : G) (x : ℝ) (k : ℕ) :=
  runMask P J b g x k ∪ rowMask P J b g x k

theorem start_mask (g : G) (x : ℝ) (l : Fin (Z J m)) :
    bit (runMask P J b g x 0) l = readBand P.S g x := by
  rw [runMask,coreMask,mask_bit (band_binary P g x),start,ite_eq_left l.isLt]

theorem input_pairs (k : ℕ) :
    (splitPairs (initial (Z J m) (a J b (k+1)))).card = multiplier J b k :=
  initial_pairs (bounds J b (k+1)).2

theorem row_pairs (g : G) (x : ℝ) (k : ℕ) :
    ((splitPairs (rowMask P J b g x k)).card:ℝ) = (multiplier J b k:ℝ) * P.digit g x :=
  mask_pairs (bounds J b (k+1)).2 (P.values g x)

variable [Fintype G]

theorem run_eq (g : G) (x : ℝ) (k : ℕ) :
    runMask P J b g x k = coreMask P J b g x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runMask,ih]
    exact mask_inter _ (antitone J b (Nat.le_succ k)) (band_binary P g x)
      (P.values g x) (P.read_le g x)

theorem run_card (g : G) (x : ℝ) (k : ℕ) :
    ((runMask P J b g x k).card:ℝ) = (a J b k:ℝ) * readBand P.S g x := by
  rw [run_eq]
  exact mask_card (bounds J b k).2 (band_binary P g x)

theorem row_card (g : G) (x : ℝ) (k : ℕ) :
    ((rowMask P J b g x k).card:ℝ) =
      profile (node P.S P.table.band (a J b (k+1)) (a J b (k+1))) g x := by
  rw [P.packet]
  exact mask_card (bounds J b (k+1)).2 (P.values g x)

theorem saved_card (g : G) (x : ℝ) (k : ℕ) :
    ((savedMask P J b g x k).card:ℝ) =
      profile (node P.S P.table.band (a J b k) (a J b (k+1))) g x := by
  rw [savedMask,run_eq,P.node_profile]
  exact mask_union_card (bounds J b k).2 (antitone J b (Nat.le_succ k))
    (band_binary P g x) (P.values g x) (P.read_le g x)

theorem run_bit (g : G) (x : ℝ) (k : ℕ) (l : Fin (Z J m)) :
    bit (runMask P J b g x k) l = gate (a J b k) l * readBand P.S g x := by
  rw [run_eq,coreMask,mask_bit (band_binary P g x)]
  by_cases h : l.val < a J b k <;> simp [gate,h]

theorem row_bit (g : G) (x : ℝ) (k : ℕ) (l : Fin (Z J m)) :
    bit (rowMask P J b g x k) l =
      profile (node P.S P.table.band (gate (a J b (k+1)) l) (gate (a J b (k+1)) l)) g x := by
  rw [rowMask,mask_bit (P.values g x),P.packet]
  by_cases h : l.val < a J b (k+1) <;> simp [gate,h]

theorem saved_bit (g : G) (x : ℝ) (k : ℕ) (l : Fin (Z J m)) :
    bit (savedMask P J b g x k) l =
      profile (node P.S P.table.band (gate (a J b k) l) (gate (a J b (k+1)) l)) g x := by
  rw [savedMask,run_eq,coreMask,rowMask,union_bit (band_binary P g x)
    (P.values g x) (P.read_le g x),P.node_profile]
  by_cases hl : l.val < a J b (k+1)
  · have h := hl.trans_le (antitone J b (Nat.le_succ k))
    simp [gate,hl,h]
  · by_cases h : l.val < a J b k <;> simp [gate,hl,h]

theorem row_sum (g : G) (x : ℝ) (k : ℕ) :
    (∑ l : Fin (Z J m),
      profile (node P.S P.table.band (gate (a J b (k+1)) l) (gate (a J b (k+1)) l)) g x) =
      profile (node P.S P.table.band (a J b (k+1)) (a J b (k+1))) g x := by
  simp_rw [← row_bit P J b g x k]
  exact (sum_bit _).trans (row_card P J b g x k)

theorem saved_sum (g : G) (x : ℝ) (k : ℕ) :
    (∑ l : Fin (Z J m),
      profile (node P.S P.table.band (gate (a J b k) l) (gate (a J b (k+1)) l)) g x) =
      profile (node P.S P.table.band (a J b k) (a J b (k+1))) g x := by
  simp_rw [← saved_bit P J b g x k]
  exact (sum_bit _).trans (saved_card P J b g x k)

/-- Both frequencies use the same set of selected positions. This is the
exact product defect, before taking any sums over delays or measures. -/
theorem row_product (g h : G) (x y : ℝ) (k : ℕ) :
    let v := node P.S P.table.band (a J b (k+1)) (a J b (k+1))
    (Z J m:ℝ) * (∑ l, bit (rowMask P J b g x k) l * bit (rowMask P J b h y k) l) -
      profile v g x * profile v h y =
      (multiplier J b k:ℝ) * P.digit g x * P.digit h y := by
  dsimp only
  simp_rw [row_bit P J b g x k,row_bit P J b h y k,P.packet]
  rw [gate_cross (bounds J b (k+1)).2,multiplier,Nat.cast_mul,
    Nat.cast_sub (bounds J b (k+1)).2]
  ring

theorem run_threshold (g : G) (x : ℝ) (k : ℕ) (l : Fin (Z J m)) :
    l ∈ runMask P J b g x k ↔ (l.val:ℝ) + 1 ≤ (a J b k:ℝ) * readBand P.S g x := by
  rw [run_eq]
  exact mask_threshold (band_binary P g x) l

theorem row_threshold (g : G) (x : ℝ) (k : ℕ) (l : Fin (Z J m)) :
    l ∈ rowMask P J b g x k ↔ (l.val:ℝ) + 1 ≤
      profile (node P.S P.table.band (a J b (k+1)) (a J b (k+1))) g x := by
  rw [P.packet]
  exact mask_threshold (P.values g x) l

theorem saved_threshold (g : G) (x : ℝ) (k : ℕ) (hk : k < J) (l : Fin (Z J m)) :
    l ∈ savedMask P J b g x k ↔ (l.val:ℝ) + 1 ≤
      profile (node P.S P.table.band (a J b k) (a J b (k+1))) g x := by
  rw [savedMask,mem_union,run_threshold,row_threshold,
    ← (store_eq P.small P.table.thin P.same (descending J b) g x hk).1,
    Far.store,Far.keep_eq P.small P.table.thin P.same (descending J b) g x hk.le,
    Far.profile_times,Far.profile_single,le_max_iff]

def schedule (J : ℕ) (b : Fin m) :=
  level ((J:ℝ)*height m) ((J:ℝ)*height b.val) J

theorem schedule_descending (hj : 0 < J) : Far.Descending J (schedule J b) :=
  level_descending hj (mul_nonneg (Nat.cast_nonneg _) (height_pos _).le)
    (mul_le_mul_of_nonneg_left (height_mono b.isLt.le) (Nat.cast_nonneg _))

theorem live_exact (hj : 0 < J) (g : G) (x : ℝ) {k : ℕ} (hk : k ≤ J) :
    ((runMask P J b g x k).card:ℝ) = P.live (schedule J b) g x k := by
  rw [run_card,P.live_value (schedule_descending J b hj) g x hk,cast_a hj b hk,schedule]

theorem saved_exact (hj : 0 < J) (g : G) (x : ℝ) {k : ℕ} (hk : k < J) :
    ((savedMask P J b g x k).card:ℝ) = P.saved (schedule J b) g x k := by
  rw [saved_card,cast_a hj b hk.le,cast_a hj b (show k+1 ≤ J from hk),
    P.saved_eq,(store_eq P.small P.table.thin P.same (schedule_descending J b hj) g x hk).1,schedule]

theorem last_sum (g : G) (x : ℝ) :
    (∑ l, bit (runMask P J b g x J) l) = (Zi J b:ℝ) * readBand P.S g x := by
  rw [sum_bit,run_card,last]

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesPackets

section FileArchCopiesTerminal
/-!
Actual data on the leaves, followed by the union of their last live masks.
Every asserted identity holds for every real x, on both sides of each cut.
No enumeration of the surviving subtype is required.
-/

noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Far (profile times covers readBand node level)
open Sparse (piece coeff)

/-- A downward closed subset of Fin z is determined by its size. -/
theorem mem_of_count {z : ℕ} (s : Finset (Fin z))
    (h : ∀ i ∈ s, ∀ j : Fin z, j.val ≤ i.val → j ∈ s) (l : Fin z) :
    l ∈ s ↔ l.val < s.card := by
  constructor
  · intro hl
    have he : initial z (l.val+1) ⊆ s := fun j hj =>
      h l hl j (Nat.le_of_lt_succ ((mem_initial j).mp hj))
    have hd := card_le_card he
    rw [initial_card (show l.val+1 ≤ z from l.isLt)] at hd
    exact hd
  · intro hl
    by_contra hn
    have he : s ⊆ initial z l.val := by
      intro j hj
      exact (mem_initial j).mpr (lt_of_not_ge fun hg => hn (h j hj l hg))
    have hd := card_le_card he
    rw [initial_card l.isLt.le] at hd
    exact hl.not_ge hd

variable {G H ρ : Type*} {m M : ℕ}
variable [Fintype ρ] (e : G × ρ ≃ H) (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

/-- All rows share X. The principal label may vary with the original leaf. -/
def leafInput (hm : 7 ≤ M) {X : ℝ} (hx : (2:ℝ)^m ≤ X)
    (j : leafSet e t r hr → H → (ZMod M)ˣ)
    (hj : ∀ i, j i (piece (copiedSteps e t r hr) i).tag = 1)
    (i : leafSet e t r hr) : Carry.Input H M where
  S := piece (copiedSteps e t r hr) i
  j := j i
  X := X
  setup := ⟨hm,(piece (copiedSteps e t r hr) i).pos,(piece (copiedSteps e t r hr) i).ordered,
    (leaf_bounds e t r hr i).2.2.2.2.2,(leaf_window e t r hr i).2.trans hx⟩
  unit := rfl
  principal := hj i

variable [Fact M.Prime] (P : leafSet e t r hr → Carry.Input H M)
variable (hS : ∀ i, (P i).S = piece (copiedSteps e t r hr) i)

def finalMask (J : ℕ) (g : H) (x : ℝ) : Finset (Fin (Z J m)) :=
  univ.biUnion (fun i : leafSet e t r hr => runMask (P i) J i.val.2 g x J)

theorem final_empty (he : ¬ (leafSet e t r hr).Nonempty) (J : ℕ) (g : H) (x : ℝ) :
    finalMask e t r hr P J g x = ∅ := by
  unfold finalMask
  refine eq_empty_of_forall_notMem fun l hl => ?_
  obtain ⟨i,_,_⟩ := mem_biUnion.mp hl
  exact he ⟨i.val,i.property⟩

variable [Fintype H]

theorem final_initial (J : ℕ) (g : H) (x : ℝ) (l : Fin (Z J m)) :
    l ∈ finalMask e t r hr P J g x ↔ l.val < (finalMask e t r hr P J g x).card := by
  unfold finalMask
  refine mem_of_count _ ?_ l
  intro i hi j hj
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  refine mem_biUnion.mpr ⟨p,hp,?_⟩
  rw [run_eq,coreMask,mem_mask] at hi ⊢
  exact ⟨hj.trans_lt hi.1,hi.2⟩

include hS in
theorem final_cover (J : ℕ) (g : H) (x : ℝ) (i : leafSet e t r hr) {l : Fin (Z J m)}
    (hl : l ∈ runMask (P i) J i.val.2 g x J) :
    covers (piece (copiedSteps e t r hr) i) g x := by
  rw [run_eq,coreMask,mem_mask,hS i] at hl
  by_contra hn
  have hu := hl.2
  rw [readBand,ite_eq_right hn] at hu
  exact zero_ne_one hu

include hS in
theorem terminal_sum (J : ℕ) (g : H) (x : ℝ) :
    (∑ i : leafSet e t r hr, ∑ l, bit (runMask (P i) J i.val.2 g x J) l) =
      profile (times J (copiedSteps e t r hr)) g x := by
  rw [← leaf_sum e t r hr (J:ℝ) g x]
  refine sum_congr rfl fun i _ => ?_
  rw [last_sum,hS i,leaf_Zi e t r hr J i]

include hS in
theorem terminal_live (J : ℕ) (hj : 0 < J) (g : H) (x : ℝ) :
    (∑ i : leafSet e t r hr,
      (P i).live (level ((J:ℝ)*height m) (coeff (copiedSteps e t r hr) J i) J) g x J) =
      profile (times J (copiedSteps e t r hr)) g x := by
  rw [← terminal_sum e t r hr P hS J g x]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_bit]
  exact (live_exact (P i) J i.val.2 hj g x le_rfl).symm

/-- The two rows of a comparison and its stored maximum at the precise
real levels of the copied step. -/
theorem leaf_comparison {J k : ℕ} (hj : 0 < J) (hk : k < J)
    (i : leafSet e t r hr) (g : H) (x : ℝ) :
    let f := level ((J:ℝ)*height m) (coeff (copiedSteps e t r hr) J i) J
    ((runMask (P i) J i.val.2 g x k).card:ℝ) = (P i).live f g x k ∧
    ((rowMask (P i) J i.val.2 g x k).card:ℝ) =
      profile (node (P i).S (P i).table.band (f (k+1)) (f (k+1))) g x ∧
    ((savedMask (P i) J i.val.2 g x k).card:ℝ) = (P i).saved f g x k ∧
    ((runMask (P i) J i.val.2 g x (k+1)).card:ℝ) = (P i).live f g x (k+1) := by
  refine ⟨live_exact (P i) J i.val.2 hj g x hk.le,?_,saved_exact (P i) J i.val.2 hj g x hk,
    live_exact (P i) J i.val.2 hj g x (show k+1 ≤ J from hk)⟩
  rw [row_card,leaf_level e t r hr hj i (show k+1 ≤ J from hk)]

variable [Group G]

include hS in
theorem final_card (J : ℕ) (g : H) (x : ℝ) :
    ((finalMask e t r hr P J g x).card:ℝ) =
      profile (times J (copiedSteps e t r hr)) g x := by
  have hd : ((univ : Finset (leafSet e t r hr)) : Set _).PairwiseDisjoint
      (fun i => runMask (P i) J i.val.2 g x J) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj => h
      (Sparse.cover_unique (copiedSteps e t r hr) (copied_disjoint e t r hr)
        (final_cover e t r hr P hS J g x i hi) (final_cover e t r hr P hS J g x j hj))
  rw [finalMask,card_biUnion hd,Nat.cast_sum,← terminal_sum e t r hr P hS J g x]
  exact sum_congr rfl fun i _ => (sum_bit (runMask (P i) J i.val.2 g x J)).symm

include hS in
theorem final_threshold (J : ℕ) (g : H) (x : ℝ) (l : Fin (Z J m)) :
    l ∈ finalMask e t r hr P J g x ↔
      (l.val:ℝ)+1 ≤ profile (times J (copiedSteps e t r hr)) g x := by
  rw [final_initial,← final_card e t r hr P hS J g x]
  exact_mod_cast (show l.val < (finalMask e t r hr P J g x).card ↔
    l.val+1 ≤ (finalMask e t r hr P J g x).card from Iff.rfl)

include hS in
theorem final_sum (J : ℕ) (g : H) (x : ℝ) :
    (∑ l, bit (finalMask e t r hr P J g x) l) =
      (J:ℝ) * profile (steps t r hr) (e.symm g).1 x := by
  rw [sum_bit,final_card e t r hr P hS J g x]
  exact copies_profile_times e (steps t r hr) J g x

end Goldbach.Cubic.Period.Arch.Dyadic.Batch

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Far (profile times)

variable {G H : Type*} {M m : ℕ} [Fact M.Prime]
    (e : G × (ZMod M)ˣ ≃ H) (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)
    (hm : 7 ≤ M) {X : ℝ} (hx : (2:ℝ)^m ≤ X)

/-- With unit residues as the fibre, normalizing by the leaf's own
second coordinate supplies the principal label without any new assumption. -/
def normalizedInput (i : leafSet e t r hr) : Carry.Input H M :=
  leafInput e t r hr hm hx (fun p g => (e.symm g).2 * p.val.1⁻¹) (by
    intro p
    change (e.symm (e (t p.val.2.val,p.val.1))).2 * p.val.1⁻¹ = 1
    rw [e.symm_apply_apply]
    exact mul_inv_cancel _) i

variable [Fintype H] [Group G]

theorem normalized_sum (J : ℕ) (g : H) (x : ℝ) :
    (∑ l, bit (finalMask e t r hr (normalizedInput e t r hr hm hx) J g x) l) =
      (J:ℝ)*profile (steps t r hr) (e.symm g).1 x :=
  final_sum e t r hr (normalizedInput e t r hr hm hx) (fun _ => rfl) J g x

theorem normalized_threshold (J : ℕ) (g : H) (x : ℝ) (l : Fin (Z J m)) :
    l ∈ finalMask e t r hr (normalizedInput e t r hr hm hx) J g x ↔
      (l.val:ℝ)+1 ≤ profile (times J (copiedSteps e t r hr)) g x :=
  final_threshold e t r hr (normalizedInput e t r hr hm hx) (fun _ => rfl) J g x l

end Goldbach.Cubic.Period.Arch.Dyadic.Batch

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch

private theorem replace_rows (J : ℕ) (E : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (u v : ℕ → ℝ) (he : ∀ k ≤ J, u k = v k) :
    E (u 0) + (∑ k ∈ range J, W (u (k+1)) (u (k+1))) -
      (∑ k ∈ range J, W (u k) (u (k+1))) =
    E (v 0) + (∑ k ∈ range J, W (v (k+1)) (v (k+1))) -
      (∑ k ∈ range J, W (v k) (v (k+1))) := by
  have hi : (∑ k ∈ range J, W (u (k+1)) (u (k+1))) =
      ∑ k ∈ range J, W (v (k+1)) (v (k+1)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [he (k+1) (mem_range.mp hk)]
  have ho : (∑ k ∈ range J, W (u k) (u (k+1))) =
      ∑ k ∈ range J, W (v k) (v (k+1)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [he k (mem_range.mp hk).le,he (k+1) (mem_range.mp hk)]
  rw [he 0 (Nat.zero_le J),hi,ho]

/-- All J+1 levels in the ordered input and in the stored maxima can
be replaced by the natural counts. This uses no equality beyond J. -/
theorem remaining_nat {G ι τ : Type*} [Group G] [Fintype ι] [Fintype τ]
    {m : ℕ} (J : ℕ) (b : Fin m) (c : τ → G) (hc : ∀ j, c j*c j = 1)
    (D : ℝ) (S : Band G) (v : ι → Band G) (hj : 0 < J) :
    Far.remaining c hc D S v J (schedule J b) =
      Far.remaining c hc D S v J (fun k => (a J b k:ℝ)) := by
  unfold Far.remaining
  exact replace_rows J
    (fun y => contribution c hc D (Far.times y (Far.single S)))
    (fun y z => contribution c hc D (Far.node S v y z))
    (schedule J b) (fun k => (a J b k:ℝ)) (fun k hk => (cast_a hj b hk).symm)

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesTerminal

section FileRieszJoint
/-!
SPDX-License-Identifier: Apache-2.0

# 共有的试验指数与真实行的计价

低段下标依行而异，补段可任意取有限形状，但先于指数固定。
三个总和的补段同时退去。有限处只需在得到上界的同一列指数上控制。
不将两条分别无界的指数列求交。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cyclotomic
open scoped Classical Topology

namespace Line

variable {G : Type}

/-- 补齐一条行，补段只在尺度选择以后发生移动。 -/
def attach (u v : Line G) (x : ℝ) : Line G :=
  letI := u.finite
  letI := v.finite
  make (Family.joined u.terms v.terms x)

def scaled (u : Line G) (r : ℝ) : Line G :=
  ⟨u.shape,u.finite,boost r u.terms⟩

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable (a : Reading E) (x : ℝ) (u v : Line Gal(E/ℚ))

def j :=
  letI := u.finite
  a.J x u.terms

def read :=
  letI := u.finite
  a.W x u.terms

def archCost := u.fee a.main.conj a.main.invol

theorem balanced :
    u.j a x + u.read a x = u.archCost a + a.main.disc * u.mass / 2 := by
  letI := u.finite
  exact a.balance x u.terms

theorem j_scaled (r : ℝ) : (u.scaled r).j a x = r^2 * u.j a x := by
  letI := u.finite
  exact a.J_boost x r u.terms

theorem j_remove :
    Tendsto (fun y => (u.attach v y).j a y - u.j a y) atTop (𝓝 0) := by
  letI := u.finite
  letI := v.finite
  exact a.J_exit u.terms v.terms

theorem read_remove :
    Tendsto (fun y => (u.attach v y).read a y - u.read a y) atTop (𝓝 0) := by
  letI := u.finite
  letI := v.finite
  exact a.W_exit u.terms v.terms

end Line

/-- 输出、倍增输入和标记输入可以选不同的补段。 -/
structure Caps (G I : Type) (J : ℕ) where
  out : Unit ⊕ (I × Fin J) → Line G
  inc : I ⊕ (I × Fin J) → Line G
  test : I ⊕ (I × Fin J) → Line G

namespace Ledger

variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype I]
variable {J : ℕ} (d : Ledger Gal(E/ℚ) I J) (a : Reading E)
variable (v : Caps Gal(E/ℚ) I J)

def withCaps (x : ℝ) :=
  (∑ h, ((d.result h).attach (v.out h) x).j a x) -
    (∑ i, (((d.leaf i).scaled (d.factor i)).attach (v.inc i) x).j a x) -
    d.Z * (∑ i, d.factor i * ((d.leaf i).attach (v.test i) x).read a x)

def bare (x : ℝ) :=
  (∑ h, (d.result h).j a x) -
    (∑ i, ((d.leaf i).scaled (d.factor i)).j a x) -
    d.Z * (∑ i, d.factor i * (d.leaf i).read a x)

theorem strip :
    Tendsto (fun x => d.withCaps a v x - d.bare a x) atTop (𝓝 0) := by
  have ho := tendsto_finsetSum Finset.univ fun h _ =>
    (d.result h).j_remove a (v.out h)
  have hi := tendsto_finsetSum Finset.univ fun i _ =>
    ((d.leaf i).scaled (d.factor i)).j_remove a (v.inc i)
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((d.leaf i).read_remove a (v.test i)).const_mul (d.factor i)
  have b := (ho.sub hi).sub (ht.const_mul d.Z)
  simp only [mul_zero,Finset.sum_const_zero,sub_zero] at b
  refine b.congr' (Eventually.of_forall fun x => ?_)
  simp only [withCaps,bare,mul_sub,Finset.sum_sub_distrib]
  ring

def archGap :=
  (∑ h, (d.result h).archCost a) - ∑ i, (d.factor i)^2 * (d.leaf i).archCost a

def valuation (x : ℝ) :=
  (∑ h, (d.result h).read a x) +
    ∑ i, d.factor i * (d.Z-d.factor i) * (d.leaf i).read a x

theorem account (hd : d.Conserved) (x : ℝ) :
    d.bare a x = d.archGap a - d.valuation a x := by
  have ho : (∑ h, (d.result h).j a x) =
      (∑ h, (d.result h).archCost a) + a.main.disc * (∑ h, (d.result h).mass) / 2 -
        ∑ h, (d.result h).read a x := by
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => eq_sub_of_add_eq ((d.result h).balanced a x)
  have hi : (∑ i, ((d.leaf i).scaled (d.factor i)).j a x) +
      d.Z * (∑ i, d.factor i * (d.leaf i).read a x) =
      (∑ i, (d.factor i)^2 * (d.leaf i).archCost a) +
        a.main.disc * (∑ i, (d.factor i)^2 * (d.leaf i).mass) / 2 +
        ∑ i, d.factor i * (d.Z-d.factor i) * (d.leaf i).read a x := by
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Line.j_scaled]
    linear_combination (d.factor i)^2 * (d.leaf i).balanced a x
  unfold Conserved at hd
  rw [bare,← sub_add_eq_sub_sub,ho,hi,hd,archGap,valuation]
  ring

/-- 试验上界与有限处上界同取一次指数，误差的极限允许非零。 -/
theorem settle (hd : d.Conserved) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {C B : ℝ} (he : Tendsto e atTop (𝓝 C))
    (h : ∃ᶠ n : ℕ in atTop, d.withCaps a v ((p:ℝ)^n) ≤ e n ∧
      d.valuation a ((p:ℝ)^n) ≤ B) :
    d.archGap a ≤ B + C := by
  have hh := ((d.strip a v).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p))).sub he
  rw [zero_sub] at hh
  have hc : -C ≤ B - d.archGap a := by
    refine le_of_tendsto_of_frequently hh (h.mono ?_)
    intro n hn
    change d.withCaps a v ((p:ℝ)^n) - d.bare a ((p:ℝ)^n) - e n ≤ _
    rw [d.account a hd]
    linarith only [hn.1,hn.2]
  linarith only [hc]

/-- 初始单片占满全部副本，标记的乘数因而为零。 -/
theorem valuation_eq (x : ℝ) :
    d.valuation a x =
      d.finalRow.read a x +
        ∑ i, ∑ k ∈ range J, ((d.stash i k).read a x +
          d.amount i (k+1) * (d.Z - d.amount i (k+1)) * (d.full i).read a x) := by
  simp only [valuation,result,leaf,factor,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_unique,Fintype.sum_prod_type,sub_self,mul_zero,zero_mul,sum_const_zero,zero_add]
  have h (i : I) : (∑ k ∈ range J, ((d.stash i k).read a x +
          d.amount i (k+1) * (d.Z - d.amount i (k+1)) * (d.full i).read a x)) =
      ∑ k : Fin J, ((d.stash i k.val).read a x +
        d.amount i (k.val+1) * (d.Z - d.amount i (k.val+1)) * (d.full i).read a x) :=
    (Fin.sum_univ_eq_sum_range (fun k => ((d.stash i k).read a x +
      d.amount i (k+1) * (d.Z - d.amount i (k+1)) * (d.full i).read a x)) J).symm
  simp only [h,Finset.sum_add_distrib]
  ring

end Ledger

section Reindex

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

/-- 对无穷处只需要一次固定重标号，不改变每项的标签作用。 -/
def places : Gal(E/ℚ) ≃ (E →+* ℂ) :=
  Fintype.equivOfCardEq (by
    rw [Embeddings.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])

def forms (c : (E →+* ℂ) → Gal(E/ℚ)) (hc : ∀ i, c i*c i = 1) (K : ℕ) (D : ℝ) :
    FormData E where
  cutoff := K
  disc := D
  conj g := c (places E g)
  invol g := hc (places E g)

variable (c : (E →+* ℂ) → Gal(E/ℚ)) (hc : ∀ i, c i*c i = 1) (K : ℕ) (D : ℝ)
variable (a : Reading E)

theorem fee_places (h : a.main = forms E c hc K D) (u : Line Gal(E/ℚ)) :
    u.archCost a = u.fee c hc := by
  letI := u.finite
  refine Eq.trans (congrArg (fun m : FormData E => u.fee m.conj m.invol) h) ?_
  change archGamma (fun g => c (places E g)) (fun g => hc (places E g)) u.terms =
    archGamma c hc u.terms
  unfold archGamma
  rw [Fintype.card_congr (places E)]
  exact congrArg (fun z : ℝ => z / (2 * Fintype.card (E →+* ℂ) : ℝ))
    ((places E).sum_comp (fun i => (arch (c i) (hc i) gamma0).onBands u.terms))

end Reindex

section Actual

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (L X Z : ℝ) (J : ℕ)
variable (a : Reading E)
variable (T : indexes F E M hd t r hr → ℕ → Slots E M) (A : Slots E M)

abbrev feeAt (B : Slots E M) {ι : Type} [Fintype ι] (u : ι → Band Gal(E/ℚ)) :=
  B.actual F (conjugation F E M) (reflection F E M) u

/-- 每一对存储和母带共享同一张表，末行按完整标签另用一张表。 -/
def Quotes (x : ℝ) : Prop :=
  a.W x (finalBand F E M hd t r hr L) ≤ feeAt F E M A (finalBand F E M hd t r hr L) ∧
  ∀ i k, k < J →
    let P := grid F E M hd t r hr hM X i
    let b := level Z (bill F E M hd t r hr L i) J
    let u := node P.S P.table.band (b k) (b (k+1))
    a.W x u ≤ feeAt F E M (T i k) u ∧
    a.W x P.bands ≤ feeAt F E M (T i k) P.bands

def price :=
  feeAt F E M A (finalBand F E M hd t r hr L) +
    bank F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
      (bill F E M hd t r hr L) X Z J T

theorem covered {x : ℝ} (hj : 0 < J)
    (h : ∀ i, 0 ≤ bill F E M hd t r hr L i ∧ bill F E M hd t r hr L i ≤ Z)
    (hq : Quotes F E M hd t r hr hM L X Z J a T A x) :
    (actual F E M hd t r hr hM L X Z J).valuation a x ≤
      price F E M hd t r hr hM L X Z J T A := by
  rw [Ledger.valuation_eq,price,bank]
  refine add_le_add hq.1 (sum_le_sum fun i _ => ?_)
  unfold Slice.saved
  dsimp only
  refine sum_le_sum fun k hk => ?_
  have hkj := mem_range.mp hk
  have h₁ := (level_descending hj (h i).1 (h i).2 k hkj).1
  have h₂ : level Z (bill F E M hd t r hr L i) J (k+1) ≤ Z :=
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (sub_nonneg.mpr (h i).2) (Nat.cast_nonneg _)))
  have hb := mul_nonneg h₁ (sub_nonneg.mpr h₂)
  exact add_le_add (hq.2 i k hkj).1
    (mul_le_mul_of_nonneg_left (hq.2 i k hkj).2 hb)

theorem arch_account {K : ℕ} {D : ℝ}
    (ha : a.main = forms E (conjugation F E M) (reflection F E M) K D) :
    (actual F E M hd t r hr hM L X Z J).archGap a =
      archGamma (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr L) -
        due F E M (indexes F E M hd t r hr) (pieceAt F E M hd t r hr hM)
          (bill F E M hd t r hr L) X Z J := by
  unfold Ledger.archGap
  simp_rw [fee_places E (conjugation F E M) (reflection F E M) K D a ha]
  exact actual_charge F E M hd t r hr hM L X Z J

/-- 在真正的有限行表上作一次共同试验。所有补段和读数在指数之前选定。
允许试验费用的极限为正，但必须在末端预留的平方预算内。 -/
def AtScale : Prop :=
  ∃ (S : indexes F E M hd t r hr → ℕ → Slots E M) (B : Slots E M)
    (u : Reading E) (V : Caps Gal(E/ℚ) (indexes F E M hd t r hr) J)
    (p K : ℕ) (D C : ℝ) (e : ℕ → ℝ),
    (∀ i k, k < J → (pieceAt F E M hd t r hr hM i).fit E M X (S i k)) ∧
    cutsEnough F E M t r hr L B ∧
    u.main = forms E (conjugation F E M) (reflection F E M) K D ∧
    p.Prime ∧ Tendsto e atTop (𝓝 C) ∧ C ≤ ((M:ℝ)-1)*L^2 ∧
    ∃ᶠ n : ℕ in atTop,
      (actual F E M hd t r hr hM L X (L*Dyadic.height m) J).withCaps u V ((p:ℝ)^n) ≤ e n ∧
      Quotes F E M hd t r hr hM L X (L*Dyadic.height m) J u S B ((p:ℝ)^n)

theorem select (hl : 0 < L) (hj : 0 < J)
    (h : ∃ᶠ X : ℝ in atTop, AtScale F E M hd t r hr hM L X J) :
    Selected F E M hd t r hr hM L J := by
  unfold Selected Floors
  refine h.mono fun x hx => ?_
  obtain ⟨S,B,u,V,p,K,D,C,e,hfit,hcut,heq,hp,he,hc,hg⟩ := hx
  refine ⟨S,B,hfit,hcut,?_⟩
  let z := L * Dyadic.height m
  let d := actual F E M hd t r hr hM L x z J
  have hw : ∀ i, 0 ≤ bill F E M hd t r hr L i ∧ bill F E M hd t r hr L i ≤ z :=
    Dyadic.leaf_weight (copyIndex F E M hd) t r hr hl.le
  have hh : d.archGap u ≤ price F E M hd t r hr hM L x z J S B + C := by
    apply d.settle u V (actual_conserved F E M hd t r hr hM L x z J hj) hp he
    exact hg.mono fun n hn => ⟨hn.1,
      covered F E M hd t r hr hM L x z J u S B hj hw hn.2⟩
  unfold d at hh
  rw [arch_account F E M hd t r hr hM L x z J u heq,price] at hh
  unfold retained
  dsimp only [feeAt,z] at hh
  linarith only [hh,hc]

end Actual

/-- 只需处理正二幂阶梯，层数与末行倍率取同一个正整数。
阈值可以依赖有限测试、数域及基本素数。 -/
def PowerTrial : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E] [IsTotallyComplex F]
    (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
    (hd : ¬ (M:ℤ) ∣ discr F) (hM : 7 ≤ M)
    (m : ℕ) (_ : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r),
    (indexes F E M hd t r hr).Nonempty →
    ∀ᶠ J : ℕ in atTop, (∃ q : ℕ, J = 2^q) →
      ∃ᶠ X : ℝ in atTop, AtScale F E M hd t r hr hM J X J

theorem reduce_to_powers (h : PowerTrial) : NetLower := by
  intro F E _ _ _ _ _ _ _ _ M _ _ hd hM m hm t r hr hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h F E M hd hM m hm t r hr hu)
  let B := 2 * (2 + cellBound E M) * Dyadic.height m ^ 2
  obtain ⟨J,hj,hp,hpow,_⟩ := Dyadic.Batch.choose_J (max B (N:ℝ))
  have hn : N ≤ J := by exact_mod_cast (le_max_right B (N:ℝ)).trans hj.le
  have hl : (0:ℝ) < J := by exact_mod_cast hp
  exact ⟨J,J,hl,hp,(le_max_left _ _).trans hj.le,
    select F E M hd t r hr hM J J hl hp (hN J hn hpow)⟩

end Goldbach.Carry.Cyc.Fiber.Assembly
end

/-!
SPDX-License-Identifier: Apache-2.0

# 按真实叶数展开试验

初始单片在每个叶位都存在。每层母带只占预先算好的前若干个叶位，
其余位置保留空低段。所有高段均可分别指定。展开后不再有任意实数
计数的假设，且叶数和行数都由既有的二进构造确定。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly

open NumberField Filter Finset
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cyclotomic
open scoped Classical Topology

namespace Line

variable {G : Type}

def emptyLine (G : Type) : Line G := make (ι := Fin 0) Fin.elim0

def enabled (u : Line G) (b : Prop) [Decidable b] : Line G :=
  if b then u else emptyLine G

def value (u : Line G) (g : G) (x : ℝ) :=
  letI := u.finite
  profile u.terms g x

theorem value_empty (g : G) (x : ℝ) : (emptyLine G).value g x = 0 := by
  change (∑ i : Fin 0, readBand (Fin.elim0 i) g x) = 0
  simp

theorem value_enabled (u : Line G) (b : Prop) [Decidable b] (g : G) (x : ℝ) :
    (u.enabled b).value g x = if b then u.value g x else 0 := by
  by_cases h : b <;> simp [enabled,h,value_empty]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem read_enabled (u : Line Gal(E/ℚ)) (b : Prop) [Decidable b]
    (a : Reading E) (x : ℝ) :
    (u.enabled b).read a x = if b then u.read a x else 0 := by
  by_cases h : b
  · rw [enabled,ite_eq_left h,ite_eq_left h]
  rw [enabled,ite_eq_right h,ite_eq_right h]
  exact a.empty x Fin.elim0

end Line

namespace Ledger

variable {G I : Type} {J z : ℕ} (d : Ledger G I J)
variable (act : I ⊕ (I × Fin J) → Finset (Fin z))

def marked (i : I ⊕ (I × Fin J)) (l : Fin z) :=
  (d.leaf i).enabled (l ∈ act i)

def Counts : Prop := ∀ i, d.factor i = ((act i).card:ℝ)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype I]
variable (b : Ledger Gal(E/ℚ) I J) (a : Reading E) (v : Caps Gal(E/ℚ) I J)
variable (extra : I ⊕ (I × Fin J) → Fin z → Line Gal(E/ℚ))

theorem leaf_bill (hc : b.Counts act) (i : I ⊕ (I × Fin J)) (x : ℝ) :
    (∑ l, (b.marked act i l).read a x) = b.factor i * (b.leaf i).read a x := by
  simp only [marked,Line.read_enabled]
  rw [← sum_filter,hc i]
  simp [nsmul_eq_mul]

def gross (x : ℝ) :=
  (∑ h, ((b.result h).attach (v.out h) x).j a x) -
    (∑ i, (((b.leaf i).scaled (b.factor i)).attach (v.inc i) x).j a x) -
    b.Z * ∑ i, ∑ l, ((b.marked act i l).attach (extra i l) x).read a x

theorem replace_leaves (hc : b.Counts act) :
    Tendsto (fun x => b.withCaps a v x - b.gross act a v extra x) atTop (𝓝 0) := by
  have e := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun l _ =>
      (b.marked act i l).read_remove a (extra i l)
  have f := tendsto_finsetSum Finset.univ fun i _ =>
    ((b.leaf i).read_remove a (v.test i)).const_mul (b.factor i)
  have h := (e.sub f).const_mul b.Z
  simp only [sum_const_zero,mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [mul_sub,sum_sub_distrib,b.leaf_bill act a hc]
  simp only [withCaps,gross]
  ring

theorem compress (hc : b.Counts act) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {C : ℝ} (he : Tendsto e atTop (𝓝 C))
    (P : ℕ → Prop) (h : ∃ᶠ n : ℕ in atTop, b.gross act a v extra ((p:ℝ)^n) ≤ e n ∧ P n) :
    ∃ e' : ℕ → ℝ, Tendsto e' atTop (𝓝 C) ∧
      ∃ᶠ n : ℕ in atTop, b.withCaps a v ((p:ℝ)^n) ≤ e' n ∧ P n := by
  have t := he.add ((b.replace_leaves act a v extra hc).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p)))
  rw [add_zero] at t
  refine ⟨_,t,h.mono fun n hn => ⟨?_,hn.2⟩⟩
  change b.withCaps a v ((p:ℝ)^n) ≤
    e n + (b.withCaps a v ((p:ℝ)^n) - b.gross act a v extra ((p:ℝ)^n))
  linarith only [hn.1]

end Ledger

section Occupation

variable {G I : Type} [Group G] [Fintype G] {M m : ℕ} [Fact M.Prime]
variable (s : I → Carry.Input G M) (y : Line G) (b : I → Fin m) (J : ℕ)

def seats : I ⊕ (I × Fin J) → Finset (Fin (Dyadic.Batch.Z J m)) :=
  Sum.elim (fun _ => univ) (fun z => Dyadic.Batch.initial (Dyadic.Batch.Z J m)
    (Dyadic.Batch.a J (b z.1) (z.2.val+1)))

def frame :=
  stack s y (fun i => (J:ℝ)*Dyadic.height (b i).val) ((J:ℝ)*Dyadic.height m) J

theorem seat_counts (hj : 0 < J) :
    (frame s y b J).Counts (seats b J) := by
  intro i
  cases i with
  | inl v =>
    change (J:ℝ)*Dyadic.height m = ((univ : Finset (Fin (Dyadic.Batch.Z J m))).card:ℝ)
    rw [card_univ,Fintype.card_fin,Dyadic.Batch.cast_Z]
  | inr v =>
    change level ((J:ℝ)*Dyadic.height m) ((J:ℝ)*Dyadic.height (b v.1).val) J (v.2.val+1) =
      ((Dyadic.Batch.initial (Dyadic.Batch.Z J m) (Dyadic.Batch.a J (b v.1) (v.2.val+1))).card:ℝ)
    rw [Dyadic.Batch.initial_card (Dyadic.Batch.bounds J (b v.1) (v.2.val+1)).2]
    exact (Dyadic.Batch.cast_a hj (b v.1) (show v.2.val+1 ≤ J from v.2.isLt)).symm

variable (g : G) (x : ℝ) (i : I) (l : Fin (Dyadic.Batch.Z J m))

theorem first_value :
    ((frame s y b J).marked (seats b J) (.inl i) l).value g x =
    Dyadic.Batch.bit (Dyadic.Batch.runMask (s i) J (b i) g x 0) l := by
  rw [Dyadic.Batch.start_mask]
  change ((start (s i)).enabled (l ∈ (univ : Finset (Fin (Dyadic.Batch.Z J m))))).value g x = _
  rw [Line.value_enabled,ite_eq_left (mem_univ _)]
  exact profile_single _ _ _

theorem other_value (k : Fin J) :
    ((frame s y b J).marked (seats b J) (.inr (i,k)) l).value g x =
    Dyadic.Batch.bit (Dyadic.Batch.rowMask (s i) J (b i) g x k.val) l := by
  change ((table (s i)).enabled
    (l ∈ Dyadic.Batch.initial (Dyadic.Batch.Z J m) (Dyadic.Batch.a J (b i) (k.val+1)))).value g x = _
  rw [Line.value_enabled,Dyadic.Batch.rowMask,Dyadic.Batch.mask_bit ((s i).values g x)]
  have h : (table (s i)).value g x = (s i).digit g x := by
    exact ((s i).packet 1 g x).trans (one_mul _)
  simp only [h,Dyadic.Batch.mem_initial]

end Occupation

section Full

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

def FullAtScale : Prop :=
  ∃ (S : indexes F E M hd t r hr → ℕ → Slots E M) (B : Slots E M)
    (u : Reading E) (V : Caps Gal(E/ℚ) (indexes F E M hd t r hr) J)
    (extra : indexes F E M hd t r hr ⊕ (indexes F E M hd t r hr × Fin J) →
      Fin (Dyadic.Batch.Z J m) → Line Gal(E/ℚ))
    (p K : ℕ) (D C : ℝ) (e : ℕ → ℝ),
    (∀ i k, k < J → (pieceAt F E M hd t r hr hM i).fit E M X (S i k)) ∧
    cutsEnough F E M t r hr (J:ℝ) B ∧
    u.main = forms E (conjugation F E M) (reflection F E M) K D ∧
    p.Prime ∧ Tendsto e atTop (𝓝 C) ∧ C ≤ ((M:ℝ)-1)*(J:ℝ)^2 ∧
    ∃ᶠ n : ℕ in atTop,
      (actual F E M hd t r hr hM (J:ℝ) X ((J:ℝ)*Dyadic.height m) J).gross
        (seats (fun i : indexes F E M hd t r hr => i.val.2) J) u V extra ((p:ℝ)^n) ≤ e n ∧
      Quotes F E M hd t r hr hM (J:ℝ) X ((J:ℝ)*Dyadic.height m) J u S B ((p:ℝ)^n)

theorem pack (hj : 0 < J) (h : FullAtScale F E M hd t r hr hM X J) :
    AtScale F E M hd t r hr hM J X J := by
  obtain ⟨S,B,u,V,extra,p,K,D,C,e,hfit,hcut,heq,hp,he,hc,hg⟩ := h
  let d := actual F E M hd t r hr hM J X ((J:ℝ)*Dyadic.height m) J
  let b := fun i : indexes F E M hd t r hr => i.val.2
  have hcounts : d.Counts (seats b J) :=
    seat_counts (grid F E M hd t r hr hM X)
      (Line.make (finalBand F E M hd t r hr J)) b J hj
  obtain ⟨f,hf,hs⟩ := d.compress (seats b J) u V extra hcounts hp he
    (fun n => Quotes F E M hd t r hr hM J X ((J:ℝ)*Dyadic.height m) J u S B ((p:ℝ)^n)) hg
  exact ⟨S,B,u,V,p,K,D,C,f,hfit,hcut,heq,hp,hf,hc,hs⟩

end Full

def FullTrial : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E] [IsTotallyComplex F]
    (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
    (hd : ¬ (M:ℤ) ∣ discr F) (hM : 7 ≤ M)
    (m : ℕ) (_ : 1 ≤ m) (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r),
    (indexes F E M hd t r hr).Nonempty →
    ∀ᶠ J : ℕ in atTop, (∃ q : ℕ, J = 2^q) →
      ∃ᶠ X : ℝ in atTop, FullAtScale F E M hd t r hr hM X J

theorem full_trial (h : FullTrial) : NetLower := by
  apply reduce_to_powers
  intro F E _ _ _ _ _ _ _ _ M _ _ hd hM m hm t r hr hu
  filter_upwards [h F E M hd hM m hm t r hr hu,eventually_gt_atTop 0] with J hJ hj
  intro hpow
  exact (hJ hpow).mono fun X hX => pack F E M hd t r hr hM X J hj hX

end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszJoint

section FileArchCopiesCap
/-!
A finite common subdivision in the frequency variable. A cell is indexed
by its left endpoint. Its right endpoint is the least strictly larger cut.
Thus repeated endpoints do not create extra rows, and equal window
endpoints give an empty indexing type.
-/
noncomputable section
open Finset
open Set (Ico Icc)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap

structure Window where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi

namespace Window
open Far (covers readBand profile)
variable {G ι : Type*} [Fintype ι] (w : Window) (v : ι → Band G)

def ends : Finset ℝ :=
  (Finset.univ.image fun i => (v i).lo) ∪ (Finset.univ.image fun i => (v i).hi)

def cuts : Finset ℝ :=
  insert w.lo (insert w.hi ((ends v).filter fun x => w.lo < x ∧ x < w.hi))

def starts := (w.cuts v).filter (fun a => a < w.hi)
abbrev Index := ↥(w.starts v)

theorem lo_cut : w.lo ∈ w.cuts v := mem_insert_self _ _

theorem hi_cut : w.hi ∈ w.cuts v :=
  mem_insert_of_mem (mem_insert_self _ _)

theorem cut_range {a : ℝ} (ha : a ∈ w.cuts v) : a ∈ Icc w.lo w.hi := by
  rcases mem_insert.mp ha with rfl|h
  · exact ⟨le_rfl,w.ordered⟩
  rcases mem_insert.mp h with rfl|h
  · exact ⟨w.ordered,le_rfl⟩
  exact ⟨(mem_filter.mp h).2.1.le,(mem_filter.mp h).2.2.le⟩

theorem inside_cut {a : ℝ} (ha : a ∈ ends v) (hl : w.lo < a) (hh : a < w.hi) :
    a ∈ w.cuts v :=
  mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ha,hl,hh⟩))

theorem start_info (i : w.Index v) : i.val ∈ w.cuts v ∧ i.val < w.hi :=
  mem_filter.mp i.property

theorem left_le (i : w.Index v) : w.lo ≤ i.val :=
  (w.cut_range v (w.start_info v i).1).1

def greaterCuts (i : w.Index v) := (w.cuts v).filter (fun y => i.val < y)

theorem after_nonempty (i : w.Index v) : (w.greaterCuts v i).Nonempty :=
  ⟨w.hi,mem_filter.mpr ⟨w.hi_cut v,(w.start_info v i).2⟩⟩

def stop (i : w.Index v) := (w.greaterCuts v i).min' (w.after_nonempty v i)

theorem stop_info (i : w.Index v) : w.stop v i ∈ w.cuts v ∧ i.val < w.stop v i :=
  mem_filter.mp (Finset.min'_mem (w.greaterCuts v i) (w.after_nonempty v i))

theorem stop_le (i : w.Index v) : w.stop v i ≤ w.hi :=
  (w.cut_range v (w.stop_info v i).1).2

theorem next_le (i : w.Index v) {y : ℝ} (hy : y ∈ w.cuts v) (hlt : i.val < y) :
    w.stop v i ≤ y :=
  Finset.min'_le (w.greaterCuts v i) y (mem_filter.mpr ⟨hy,hlt⟩)

theorem apart {i j : w.Index v} (hne : i ≠ j) :
    w.stop v i ≤ j.val ∨ w.stop v j ≤ i.val := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Subtype.ext h)) with h|h
  · exact Or.inl (w.next_le v i (w.start_info v j).1 h)
  · exact Or.inr (w.next_le v j (w.start_info v i).1 h)

theorem inside {x : ℝ} {i : w.Index v} (hx : x ∈ Ico i.val (w.stop v i)) :
    x ∈ Ico w.lo w.hi :=
  ⟨(w.left_le v i).trans hx.1,hx.2.trans_le (w.stop_le v i)⟩

theorem unique {x : ℝ} {i j : w.Index v}
    (hi : x ∈ Ico i.val (w.stop v i)) (hj : x ∈ Ico j.val (w.stop v j)) : i = j := by
  by_contra hn
  rcases w.apart v hn with h|h
  · exact hi.2.not_ge (h.trans hj.1)
  · exact hj.2.not_ge (h.trans hi.1)

/-- The left endpoint of the desired cell is the greatest cut at most x. -/
theorem partition {x : ℝ} (hx : x ∈ Ico w.lo w.hi) :
    ∃! i : w.Index v, x ∈ Ico i.val (w.stop v i) := by
  let s := (w.cuts v).filter fun a => a ≤ x
  have hs : s.Nonempty := ⟨w.lo,mem_filter.mpr ⟨w.lo_cut v,hx.1⟩⟩
  have ha := mem_filter.mp (show s.max' hs ∈ (w.cuts v).filter (fun a => a ≤ x)
    from Finset.max'_mem s hs)
  let i : w.Index v := ⟨s.max' hs,mem_filter.mpr ⟨ha.1,ha.2.trans_lt hx.2⟩⟩
  have hi : x ∈ Ico i.val (w.stop v i) := by
    refine ⟨ha.2,lt_of_not_ge fun hn => ?_⟩
    have he : w.stop v i ∈ s := mem_filter.mpr ⟨(w.stop_info v i).1,hn⟩
    exact (w.stop_info v i).2.not_ge (Finset.le_max' s _ he)
  exact ⟨i,hi,fun j hj => w.unique v hj hi⟩

theorem empty_index (he : w.lo = w.hi) : IsEmpty (w.Index v) :=
  ⟨fun i => (w.start_info v i).2.not_ge (he.symm.le.trans (w.left_le v i))⟩

theorem endpoint_le {i : w.Index v} {x y : ℝ} (hx : x ∈ Ico i.val (w.stop v i))
    (hy : y ∈ ends v) : y ≤ x ↔ y ≤ i.val := by
  refine ⟨fun h => le_of_not_gt fun hn => ?_,fun h => h.trans hx.1⟩
  have hc := w.inside_cut v hy ((w.left_le v i).trans_lt hn) (h.trans_lt (w.inside v hx).2)
  exact hx.2.not_ge ((w.next_le v i hc hn).trans h)

theorem read_constant (j : ι) (g : G) {i : w.Index v} {x : ℝ}
    (hx : x ∈ Ico i.val (w.stop v i)) :
    readBand (v j) g x = readBand (v j) g i.val := by
  have hl : (v j).lo ∈ ends v := mem_union_left _ (mem_image_of_mem (fun i => (v i).lo) (mem_univ j))
  have hh : (v j).hi ∈ ends v := mem_union_right _ (mem_image_of_mem (fun i => (v i).hi) (mem_univ j))
  have hu : x < (v j).hi ↔ i.val < (v j).hi := by
    rw [← not_le,← not_le,w.endpoint_le v hx hh]
  have he : covers (v j) g x ↔ covers (v j) g i.val := by
    rw [covers,covers,w.endpoint_le v hx hl,hu]
  by_cases h : covers (v j) g x
  · rw [readBand,ite_eq_left h,readBand,ite_eq_left (he.mp h)]
  · rw [readBand,ite_eq_right h,readBand,ite_eq_right (mt he.mpr h)]

theorem profile_constant (g : G) {i : w.Index v} {x : ℝ}
    (hx : x ∈ Ico i.val (w.stop v i)) :
    profile v g x = profile v g i.val :=
  sum_congr rfl fun j _ => w.read_constant v j g hx

/-- Every label uses exactly the same cuts. -/
def tiles (f : G → ℝ → ℝ) (p : G × w.Index v) : Band G :=
  ⟨p.1,f p.1 p.2.val,p.2.val,w.stop v p.2,w.pos.trans_le (w.left_le v p.2),
    (w.stop_info v p.2).2.le⟩

theorem tile_bounds (f : G → ℝ → ℝ) (p : G × w.Index v) :
    w.lo ≤ (w.tiles v f p).lo ∧ (w.tiles v f p).lo < (w.tiles v f p).hi ∧
    (w.tiles v f p).hi ≤ w.hi :=
  ⟨w.left_le v p.2,(w.stop_info v p.2).2,w.stop_le v p.2⟩

theorem tiles_disjoint (f : G → ℝ → ℝ) : DisjointTags (w.tiles v f) :=
  fun p q hn ht => w.apart v (i := p.2) (j := q.2) (fun h => hn (Prod.ext ht h))

def cap (Z : ℝ) := w.tiles v (fun g x => Z - profile v g x)

def Supported : Prop := ∀ g x, x ∉ Ico w.lo w.hi → profile v g x = 0

def fill (Z x : ℝ) := if x ∈ Ico w.lo w.hi then Z else 0

theorem cap_disjoint (Z : ℝ) : DisjointTags (w.cap v Z) := w.tiles_disjoint v _

theorem cap_bounds {Z : ℝ} (hb : ∀ g x, 0 ≤ profile v g x ∧ profile v g x ≤ Z)
    (p : G × w.Index v) : 0 ≤ (w.cap v Z p).amp ∧ (w.cap v Z p).amp ≤ Z :=
  ⟨sub_nonneg.mpr (hb p.1 p.2.val).2,sub_le_self _ (hb p.1 p.2.val).1⟩

theorem cap_nat {z : ℕ} (hc : ∀ g x, ∃ n : ℕ, n ≤ z ∧ profile v g x = (n:ℝ))
    (p : G × w.Index v) : ∃ n : ℕ, n ≤ z ∧ (w.cap v z p).amp = (n:ℝ) := by
  obtain ⟨n,hn,he⟩ := hc p.1 p.2.val
  refine ⟨z-n,Nat.sub_le _ _,?_⟩
  change (z:ℝ) - profile v p.1 p.2.val = ((z-n:ℕ):ℝ)
  rw [he,Nat.cast_sub hn]

variable [Fintype G]

theorem tiles_at (f : G → ℝ → ℝ) (g : G) {i : w.Index v} {x : ℝ}
    (hx : x ∈ Ico i.val (w.stop v i)) : profile (w.tiles v f) g x = f g i.val := by
  unfold profile
  rw [sum_eq_single (g,i)]
  · have hc : covers (w.tiles v f (g,i)) g x := ⟨rfl,hx⟩
    rw [readBand,ite_eq_left hc]
    rfl
  · intro p _ hn
    have he : ¬ covers (w.tiles v f p) g x := by
      intro h
      exact hn (Prod.ext h.1 (w.unique v (i := p.2) h.2 hx))
    rw [readBand,ite_eq_right he]
  · simp

theorem tiles_zero (f : G → ℝ → ℝ) : w.Supported (w.tiles v f) := by
  intro g x hx
  refine sum_eq_zero fun p _ => ?_
  have he : ¬ covers (w.tiles v f p) g x := fun h => hx (w.inside v (i := p.2) h.2)
  rw [readBand,ite_eq_right he]

theorem sample (f : ℝ → ℝ) (g : G) (x : ℝ) :
    profile (w.tiles v (fun h y => f (profile v h y))) g x =
      if x ∈ Ico w.lo w.hi then f (profile v g x) else 0 := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · obtain ⟨i,hi,_⟩ := w.partition v hx
    rw [ite_eq_left hx,w.tiles_at v _ g hi,w.profile_constant v g hi]
  · rw [ite_eq_right hx]
    exact w.tiles_zero v _ g x hx

theorem cap_profile (hs : w.Supported v) (Z : ℝ) (g : G) (x : ℝ) :
    profile (w.cap v Z) g x = w.fill Z x - profile v g x := by
  unfold cap fill
  rw [w.sample v (fun y => Z-y) g x]
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx,ite_eq_left hx]
  · rw [ite_eq_right hx,ite_eq_right hx,hs g x hx,sub_zero]

end Window
end Goldbach.Cubic.Period.Arch.Cap
end
end FileArchCopiesCap

section FileArchCopiesCapMove
/-!
The high rows are moved in the original frequency variable. Width is a
logarithmic integral, hence can be computed before the move. On each
multiplicative orbit just two possible positions remain, even when they
coincide. All equalities of profiles here are pointwise.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Window
open Far (covers readBand profile single)

variable {G ι κ : Type*} {X p Z : ℝ}

theorem read_move (b : Band G) (hX : 0 < X) (g : G) (x : ℝ) :
    readBand (b.move X hX) g x = readBand b g (x/X) := by
  have he : covers (b.move X hX) g x ↔ covers b g (x/X) := by
    simp only [covers,Band.move,le_div_iff₀ hX,div_lt_iff₀ hX]
  have ha : (b.move X hX).amp = b.amp := rfl
  simp only [readBand,he,ha]

variable [Fintype ι] [Fintype κ] (v : ι → Band G) (u : κ → Band G)

theorem joined_profile (hX : 0 < X) (g : G) (x : ℝ) :
    profile (Family.joined v u X) g x = profile v g x + profile u g (x/X) := by
  simp only [profile,Family.joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Family.shifted,dite_eq_left hX,read_move]

def labelWidth (g : G) := ∑ i, if (v i).tag = g then (v i).width else 0

theorem label_join (hX : 0 < X) (g : G) :
    labelWidth (Family.joined v u X) g = labelWidth v g + labelWidth u g := by
  let f (b : Band G) : ℝ := if b.tag = g then b.width else 0
  have hf (b : Band G) : f (b.move X hX) = f b := by
    unfold f
    by_cases ht : b.tag = g
    · have ht' : (b.move X hX).tag = g := ht
      rw [ite_eq_left ht',ite_eq_left ht,Band.width_move]
    · have ht' : (b.move X hX).tag ≠ g := ht
      rw [ite_eq_right ht',ite_eq_right ht]
  change (∑ i, f (Family.joined v u X i)) = (∑ i, f (v i)) + ∑ j, f (u j)
  simp only [Family.joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Family.shifted,dite_eq_left hX,hf]

theorem label_congr (g : G) (h : ∀ x, profile v g x = profile u g x) :
    labelWidth v g = labelWidth u g := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => (v i).hi)).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => (u j).hi)).bddAbove
  have hv (i : ι) : (v i).hi ≤ max a b :=
    le_max_of_le_left (ha ⟨i,rfl⟩)
  have hu (j : κ) : (u j).hi ≤ max a b :=
    le_max_of_le_right (hb ⟨j,rfl⟩)
  unfold labelWidth
  rw [← Mass.label_width v hv g,← Mass.label_width u hu g,funext h]

theorem width_sum [Fintype G] : Family.width v = ∑ g, labelWidth v g := by
  unfold labelWidth Family.width
  rw [Finset.sum_comm (s := univ (α := G))]
  simp

variable (w : Window)

/-- Any two rows adding to a constant window have the same combined
label width for every positive displacement. -/
theorem paired_width (hX : 0 < X) (g : G)
    (h : ∀ x, profile v g x + profile u g x = w.fill Z x) :
    labelWidth (Family.joined v u X) g = Z * Real.log (w.hi / w.lo) := by
  let b : Band G := ⟨g,Z,w.lo,w.hi,w.pos,w.ordered⟩
  have he (x : ℝ) : profile (Family.joined v u 1) g x = profile (single b) g x := by
    rw [joined_profile v u zero_lt_one,div_one,h,Far.profile_single]
    have hc : covers b g x ↔ x ∈ Ico w.lo w.hi := ⟨fun a => a.2,fun a => ⟨rfl,a⟩⟩
    have ha : b.amp = Z := rfl
    simp only [fill,readBand,hc,ha]
  rw [label_join v u hX,← label_join v u zero_lt_one,label_congr _ _ g he]
  simp [labelWidth,single,b,Band.width]

theorem ratio (he : w.hi = p * w.lo) : w.hi / w.lo = p := by
  rw [he,mul_div_cancel_right₀ _ w.pos.ne']

/-- A half-open window of ratio p meets every positive orbit exactly once. -/
theorem representative (hp : 1 < p) (he : w.hi = p * w.lo) {x : ℝ} (hx : 0 < x) :
    ∃! r : ℤ, x*p^r ∈ Ico w.lo w.hi := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (div_pos hx w.pos) hp
  have hrep : x*p^(-k) ∈ Ico w.lo w.hi := by
    rw [zpow_neg,← div_eq_mul_inv]
    have hk0 : 0 < p^k := zpow_pos hp0 k
    refine ⟨(le_div_iff₀ hk0).mpr ?_,(div_lt_iff₀ hk0).mpr ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ w.pos).mp hk.1
    · have ht := (div_lt_iff₀ w.pos).mp hk.2
      rw [zpow_add₀ hp0.ne',zpow_one] at ht
      rw [he,mul_comm (p*w.lo),← mul_assoc]
      exact ht
  have excl {i j : ℤ} (hi : x*p^i ∈ Ico w.lo w.hi)
      (hj : x*p^j ∈ Ico w.lo w.hi) (hlt : i < j) : False := by
    have hij : i+1 ≤ j := by omega
    have hle : p^(i+1) ≤ p^j := (zpow_right_strictMono₀ hp).monotone hij
    apply hj.2.not_ge
    calc
      w.hi = w.lo * p := he.trans (mul_comm _ _)
      _ ≤ x*p^i*p := mul_le_mul_of_nonneg_right hi.1 hp0.le
      _ = x*p^(i+1) := by rw [zpow_add₀ hp0.ne',zpow_one,mul_assoc]
      _ ≤ x*p^j := mul_le_mul_of_nonneg_left hle hx.le
  refine ⟨-k,hrep,fun j hj => ?_⟩
  exact le_antisymm (le_of_not_gt (excl hrep hj)) (le_of_not_gt (excl hj hrep))

/-- The first position reads the original profile and the second its
complement. For n = 0 both contributions are at the same position. -/
theorem orbit (hs : w.Supported v) (hp : 1 < p) (he : w.hi = p * w.lo)
    (hc : ∀ g x, profile u g x = w.fill Z x - profile v g x)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℤ, x*p^r ∈ Ico w.lo w.hi ∧ ∀ k : ℤ,
      profile (Family.joined v u (p^n)) g (x*p^k) =
        (if k = r then profile v g (x*p^r) else 0) +
        (if k = r + (n:ℤ) then Z - profile v g (x*p^r) else 0) := by
  obtain ⟨r,hr,hu⟩ := w.representative hp he hx
  have hp0 := zero_lt_one.trans hp
  have hv (k : ℤ) : profile v g (x*p^k) =
      if k = r then profile v g (x*p^r) else 0 := by
    by_cases h : k = r
    · simp [h]
    · rw [ite_eq_right h,hs g _ (fun b => h (hu k b))]
  have hh (k : ℤ) : profile u g (x*p^k) =
      if k = r then Z - profile v g (x*p^r) else 0 := by
    rw [hc,fill,hv k]
    by_cases h : k = r
    · simp [h,hr]
    · rw [ite_eq_right (fun b => h (hu k b)),ite_eq_right h,ite_eq_right h,sub_zero]
  refine ⟨r,hr,fun k => ?_⟩
  have hd : x*p^k / (p^n) = x*p^(k-(n:ℤ)) := by
    rw [zpow_sub₀ hp0.ne',zpow_natCast,mul_div_assoc]
  rw [joined_profile v u (pow_pos hp0 n),hd,hv k,hh (k-(n:ℤ))]
  simp only [sub_eq_iff_eq_add]

theorem orbit_hasSum (hs : w.Supported v) (hp : 1 < p) (he : w.hi = p * w.lo)
    (hc : ∀ g x, profile u g x = w.fill Z x - profile v g x)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ => profile (Family.joined v u (p^n)) g (x*p^k)) Z := by
  obtain ⟨r,_,h⟩ := w.orbit v u hs hp he hc n g hx
  have ha := (hasSum_ite_eq r (profile v g (x*p^r))).add
    (hasSum_ite_eq (r+(n:ℤ)) (Z - profile v g (x*p^r)))
  have heq : profile v g (x*p^r) + (Z - profile v g (x*p^r)) = Z := by
    rw [add_comm,sub_add_cancel]
  rw [heq] at ha
  simp_rw [h]
  exact ha

theorem binary_location (hs : w.Supported v) (hp : 1 < p) (he : w.hi = p * w.lo)
    (hc : ∀ g x, profile u g x = w.fill 1 x - profile v g x)
    (hv : ∀ g x, profile v g x = 0 ∨ profile v g x = 1)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃ j : ℤ, ∀ k : ℤ,
      profile (Family.joined v u (p^n)) g (x*p^k) = if k = j then 1 else 0 := by
  obtain ⟨r,_,h⟩ := w.orbit v u hs hp he hc n g hx
  rcases hv g (x*p^r) with h0|h1
  · exact ⟨r+(n:ℤ),fun k => by simp [h k,h0]⟩
  · exact ⟨r,fun k => by simp [h k,h1]⟩

theorem binary_orbit (hs : w.Supported v) (hp : 1 < p) (he : w.hi = p * w.lo)
    (hc : ∀ g x, profile u g x = w.fill 1 x - profile v g x)
    (hv : ∀ g x, profile v g x = 0 ∨ profile v g x = 1)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, profile (Family.joined v u (p^n)) g (x*p^k) = 1 := by
  obtain ⟨j,h⟩ := w.binary_location v u hs hp he hc hv n g hx
  refine ⟨j,by simp [h j],fun k hk => ?_⟩
  by_contra hn
  simp [h k,hn] at hk

variable [Fintype G]

theorem cap_join (hs : w.Supported v) (Z : ℝ) (hX : 0 < X) (g : G) (x : ℝ) :
    profile (Family.joined v (w.cap v Z) X) g x =
      profile v g x + (w.fill Z (x/X) - profile v g (x/X)) := by
  rw [joined_profile v _ hX,w.cap_profile v hs]

theorem cap_width (hs : w.Supported v) (Z : ℝ) (hX : 0 < X) (g : G) :
    labelWidth (Family.joined v (w.cap v Z) X) g = Z * Real.log (w.hi/w.lo) := by
  apply w.paired_width v _ hX g
  intro x
  rw [w.cap_profile v hs]
  rw [add_comm,sub_add_cancel]

theorem cap_total (hs : w.Supported v) (Z : ℝ) (hX : 0 < X) (he : w.hi = p*w.lo) :
    Family.width (Family.joined v (w.cap v Z) X) = Fintype.card G * (Z * Real.log p) := by
  rw [width_sum]
  simp only [w.cap_width v hs Z hX,w.ratio he,sum_const,card_univ,nsmul_eq_mul]

theorem cap_orbit (hs : w.Supported v) (Z : ℝ) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℤ, x*p^r ∈ Ico w.lo w.hi ∧ ∀ s : Finset ℤ, r ∈ s → r+(n:ℤ) ∈ s →
      ∑ k ∈ s, profile (Family.joined v (w.cap v Z) (p^n)) g (x*p^k) = Z := by
  obtain ⟨r,hr,h⟩ := w.orbit v _ hs hp he (w.cap_profile v hs Z) n g hx
  refine ⟨r,hr,fun s h₁ h₂ => ?_⟩
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',h₁,h₂,ite_true]
  rw [add_comm,sub_add_cancel]

end Goldbach.Cubic.Period.Arch.Cap.Window
end
end FileArchCopiesCapMove

section FileArchCopiesRoute
/-!
Rerouting in the period window. The map satisfies the natural
counting identity of Mixer.balance. The common mesh is
made from a dependent sum of all rows. Each row is evaluated separately
on its cells, before applying the map to the entire vector.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Route
open Far (profile)

variable {B G : Type*} {ι : B → Type*} {z : ℕ} {O : (B → ℕ) → B → ℕ}

def Balanced [Fintype B] (F : (B → ℕ) → B → ℕ) : Prop :=
  ∀ q (f : ℕ → ℕ), ∑ b, f (F q b) = ∑ b, f (q b)

section Counts
variable [Fintype B]

theorem Balanced.source (hO : Balanced O) (q : B → ℕ) (b : B) :
    ∃ a, O q b = q a := by
  by_contra hn
  let f (n : ℕ) := if O q b = n then 1 else 0
  have hz : (∑ a, f (q a)) = 0 :=
    sum_eq_zero fun a _ => ite_eq_right (fun he => hn ⟨a,he⟩)
  have hle : f (O q b) ≤ ∑ a, f (O q a) :=
    single_le_sum (fun a _ => Nat.zero_le (f (O q a))) (mem_univ b)
  rw [hO q f,hz] at hle
  simp [f] at hle

theorem Balanced.zero (hO : Balanced O) : O 0 = 0 := by
  funext b
  obtain ⟨a,ha⟩ := hO.source 0 b
  exact ha

theorem Balanced.le (hO : Balanced O) {q : B → ℕ} (hq : ∀ a, q a ≤ z) (b : B) :
    O q b ≤ z := by
  obtain ⟨a,ha⟩ := hO.source q b
  exact ha.trans_le (hq a)

theorem Balanced.powers (hO : Balanced O) (q : B → ℕ) (d : ℕ) :
    ∑ b, (O q b:ℝ)^d = ∑ b, (q b:ℝ)^d := by
  simpa only [Nat.cast_sum,Nat.cast_pow] using
    congrArg (fun n : ℕ => (n:ℝ)) (hO q (fun a => a^d))

end Counts

def rest (z : ℕ) (q : B → ℕ) : B → ℕ := fun b => z - q b

variable [∀ b, Fintype (ι b)] (w : Window) (v : ∀ b, ι b → Band G)

def deck (i : Σ b, ι b) : Band G := v i.1 i.2

def countAt (g : G) (x : ℝ) (b : B) : ℕ := ⌊profile (v b) g x⌋₊

structure Valid (z : ℕ) : Prop where
  support : ∀ b, w.Supported (v b)
  integer : ∀ b g x, ∃ n : ℕ, n ≤ z ∧ profile (v b) g x = (n:ℝ)

variable {w v}

theorem Valid.spec (h : Valid w v z) (g : G) (x : ℝ) (b : B) :
    countAt v g x b ≤ z ∧ profile (v b) g x = (countAt v g x b:ℝ) := by
  obtain ⟨n,hn,he⟩ := h.integer b g x
  unfold countAt
  rw [he,Nat.floor_natCast]
  exact ⟨hn,rfl⟩

theorem Valid.outside (h : Valid w v z) (g : G) {x : ℝ} (hx : x ∉ Ico w.lo w.hi) :
    countAt v g x = 0 := by
  funext b
  simp only [countAt,h.support b g x hx,Nat.floor_zero,Pi.zero_apply]

variable [Fintype B] (w v)

/-- Every row, including an empty row, uses this same finite index. -/
abbrev Slots := G × w.Index (deck v)

theorem constant_vector (g : G) {i : w.Index (deck v)} {x : ℝ}
    (hx : x ∈ Ico i.val (w.stop (deck v) i)) :
    countAt v g x = countAt v g i.val := by
  funext b
  have he : profile (v b) g x = profile (v b) g i.val :=
    sum_congr rfl fun j _ => w.read_constant (deck v) ⟨b,j⟩ g hx
  unfold countAt
  rw [he]

def rows (F : (B → ℕ) → B → ℕ) (b : B) : Slots w v → Band G :=
  w.tiles (deck v) (fun g x => (F (countAt v g x) b:ℝ))

abbrev low (F : (B → ℕ) → B → ℕ) := rows w v F

/-- Apply the routing map anew to the vector of input complements. -/
abbrev high (z : ℕ) (F : (B → ℕ) → B → ℕ) :=
  rows w v (fun q => F (rest z q))

theorem bounds (F : (B → ℕ) → B → ℕ) (b : B) (i : Slots w v) :
    w.lo ≤ (rows w v F b i).lo ∧ (rows w v F b i).lo < (rows w v F b i).hi ∧
      (rows w v F b i).hi ≤ w.hi :=
  w.tile_bounds (deck v) _ i

theorem disjoint (F : (B → ℕ) → B → ℕ) (b : B) :
    DisjointTags (rows w v F b) := w.tiles_disjoint (deck v) _

variable {w v}

theorem low_amp (h : Valid w v z) (hO : Balanced O) (b : B) (i : Slots w v) :
    ∃ n : ℕ, n ≤ z ∧ (low w v O b i).amp = (n:ℝ) :=
  ⟨O (countAt v i.1 i.2.val) b,hO.le (fun a => (h.spec i.1 i.2.val a).1) b,rfl⟩

theorem high_amp (hO : Balanced O) (z : ℕ) (b : B) (i : Slots w v) :
    ∃ n : ℕ, n ≤ z ∧ (high w v z O b i).amp = (n:ℝ) :=
  ⟨O (rest z (countAt v i.1 i.2.val)) b,
    hO.le (fun a => Nat.sub_le z (countAt v i.1 i.2.val a)) b,rfl⟩

variable [Fintype G] (w v)

theorem support (F : (B → ℕ) → B → ℕ) (b : B) : w.Supported (rows w v F b) :=
  w.tiles_zero (deck v) _

theorem on_window (F : (B → ℕ) → B → ℕ) (b : B) (g : G) {x : ℝ}
    (hx : x ∈ Ico w.lo w.hi) :
    profile (rows w v F b) g x = (F (countAt v g x) b:ℝ) := by
  obtain ⟨i,hi,_⟩ := w.partition (deck v) hx
  unfold rows
  rw [w.tiles_at (deck v) _ g hi,constant_vector w v g hi]

theorem high_profile (z : ℕ) (F : (B → ℕ) → B → ℕ) (b : B) (g : G) (x : ℝ) :
    profile (high w v z F b) g x =
      if x ∈ Ico w.lo w.hi then (F (rest z (countAt v g x)) b:ℝ) else 0 := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx]
    exact on_window w v (fun q => F (rest z q)) b g hx
  · rw [ite_eq_right hx]
    exact support w v (fun q => F (rest z q)) b g x hx

variable {w v}

theorem low_profile (h : Valid w v z) (hO : Balanced O) (b : B) (g : G) (x : ℝ) :
    profile (low w v O b) g x = (O (countAt v g x) b:ℝ) := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · exact on_window w v O b g hx
  · rw [support w v O b g x hx,h.outside g hx,hO.zero,Pi.zero_apply,Nat.cast_zero]

theorem low_valid (h : Valid w v z) (hO : Balanced O) : Valid w (low w v O) z := by
  refine ⟨support w v O,fun b g x => ?_⟩
  exact ⟨_,hO.le (fun a => (h.spec g x a).1) b,low_profile h hO b g x⟩

theorem high_valid (w : Window) (v : ∀ b, ι b → Band G) (z : ℕ) (hO : Balanced O) :
    Valid w (high w v z O) z := by
  refine ⟨support w v (fun q => O (rest z q)),fun b g x => ?_⟩
  rw [high_profile]
  split
  · exact ⟨_,hO.le (fun a => Nat.sub_le z (countAt v g x a)) b,rfl⟩
  · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩

end Goldbach.Cubic.Period.Arch.Cap.Route
end
end FileArchCopiesRoute

section FileGBCooling
/-!
# 给共同基底预留高度

同时平移频率表、混合行坐标与前缀。矩形能量只在平移前检查一次。
-/

noncomputable section
namespace OAI.NumberTheory.Beal

open ProbeCalculus Cone Filter NumberField Finset

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {B F : Type} [Fintype B] [Finite F] [AddCommGroup F] {H t d : ℝ}

namespace ProbeCalculus.BProbe

theorem tap_drop (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (tap (t+d) : BProbe L I (fun _ => F)).cool d = tap t := by
  apply raw_injective
  rw [raw_cool _ hd,raw_tap (add_nonneg ht hd),Probe.shift_tap,up_add,add_neg_cancel_right,
    ← raw_tap ht]
  exact sup_eq_left.mpr (tap t).floor

theorem tuple_drop (P : B → BProbe L I (fun _ => F)) (d : ℝ) :
    (tuple P).cool d = tuple fun j => (P j).cool d := by
  simp only [tuple,cool_finset_sup,cool_pull]

theorem flag_drop (e : (B → F) ≃+ (B → F)) {h : B → ℝ}
    (ht : ∀ i, 0 ≤ h i) (hd : 0 ≤ d) :
    (flag e (fun i => h i+d) : BProbe L I (fun _ => B → F)).cool d = flag e h := by
  rw [flag,flag,cool_pull,tuple_drop]
  simp_rw [tap_drop (ht _) hd]

end ProbeCalculus.BProbe
namespace Jets
open ProbeCalculus.BProbe

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p}
variable {m n : ℕ} [NeZero m] [NeZero n] {P : Prism p K}

theorem cut_drop (h : m ∣ n) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (cut K h (t+d) : BProbe L I (fun _ => ModO K n)).cool d = cut K h t := by
  rw [cut,cool_pull,tap_drop ht hd,cut]

theorem prefix_drop (h : m ∣ n) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (tupleCut K B h (t+d) : BProbe L I (fun _ => B → ModO K n)).cool d = tupleCut K B h t := by
  rw [tupleCut,tuple_drop,tupleCut]
  simp_rw [cut_drop h ht hd]

namespace Table
variable {D A : Type} (G : Table p K D A)

theorem rect_drop (hh : G.fits b (H+d)) (hH : 0 ≤ H) (hd : 0 ≤ d) (i : D) :
    (G.rect b (H+d) i).cool d = G.rect b H i := by
  have h := G.flat hh i
  have h' := G.flat (G.restrict hh hH (le_add_of_nonneg_right hd)) i
  apply Strip.ext
  funext r
  change (G.rect b (H+d) i).cool d r = G.rect b H i r
  by_cases hr : 0 < r
  · rw [Strip.cool_apply _ hd]
    by_cases hi : r ∈ G.band i
    · rw [h.of_mem hi,h'.of_mem hi,add_sub_cancel_right,max_eq_right hH]
    · rw [h.2 r hr,h'.2 r hr,Band.up_of_notMem _ _ _ hi,max_eq_left (sub_nonpos.mpr hd)]
      exact Band.up_of_notMem _ _ _ hi |>.symm
  · rw [Strip.off _ (le_of_not_gt hr),Strip.off _ (le_of_not_gt hr)]

variable (T : Frame L P b) (I : Sector) (hn : p.val^b.n ∣ n)

theorem entry_drop (q : D → A → ℕ) (hh : G.fits b (H+d)) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (i : D × A) :
    (G.entry T I hn q (H+d) i).cool d = G.entry T I hn q H i := by
  rw [entry,entry,Frame.liftProbe,Frame.liftProbe,cool_pull,cool_pull,T.jet_cool I _ _ _ hd,
    G.rect_drop hh hH hd]

theorem bundle_drop [Fintype D] [Fintype A] (q : D → A → ℕ)
    (hh : G.fits b (H+d)) (hH : 0 ≤ H) (hd : 0 ≤ d) :
    (G.bundle T I hn q (H+d)).cool d = G.bundle T I hn q H := by
  rw [G.bundle_entries,G.bundle_entries T I hn q H,cool_finset_sup]
  exact Finset.sup_congr rfl fun i _ => G.entry_drop T I hn q hh hH hd i

theorem family_drop [Fintype D] [Fintype A] (q : B → D → A → ℕ)
    (hh : G.fits b (H+d)) (hH : 0 ≤ H) (hd : 0 ≤ d) :
    (tuple (fun i => G.bundle T I hn (q i) (H+d))).cool d =
      tuple (fun i => G.bundle T I hn (q i) H) := by
  rw [tuple_drop]
  simp_rw [G.bundle_drop T I hn _ hh hH hd]

end Table
end Jets
end OAI.NumberTheory.Beal
end

/-!
# 由标记行和混合行供给储备坐标上的共同读数

允许非零公共基底及旧前缀。在模 n 的同一坐标系中作差。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic
open FlagOverlap (Gets gets_sup gets_pull gets_all gets_bot basal reduceTuple gets_cool)
open Capacity.Pull (common)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {C : Cut} {d H U t : ℝ}

namespace Reserve

section
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {Z M A T : BProbe L C.J X} {x z : W.Val X}

theorem below : Z ≤ common Z M A T :=
  le_inf (le_inf le_sup_left le_sup_left) le_sup_left

theorem shared (hx : Gets W C d Z x) (hz : Gets W C d Z z)
    (hm : Gets W C d M x) (ha : Gets W C d A (x+z)) :
    Gets W C d (common Z M A T) z := by
  have hu : Gets W C d Z (x+z) := World.Has.add hx hz
  have hp : Gets W C d (common Z M A T) (x+z) :=
    (gets_sup.mpr ⟨hu,ha⟩).mono (inf_le_left.trans inf_le_right)
  have hq : Gets W C d (common Z M A T) x :=
    (gets_sup.mpr ⟨hx,hm⟩).mono (inf_le_left.trans inf_le_left)
  have hh : Gets W C d (common Z M A T) ((x+z)-x) := World.Has.sub hp hq
  rwa [add_sub_cancel_left] at hh

end

variable {K : Type} [Field K] [NumberField K]
variable {B : Type} [Fintype B] {m n : ℕ} [NeZero m] [NeZero n]
variable {x z : B → W.Val (fun _ => 𝓞 K)}

theorem reduce_add (x z : B → W.Val (fun _ => 𝓞 K)) (n : ℕ) :
    reduceTuple n W (x+z) = reduceTuple n W x + reduceTuple n W z := by
  funext i w j
  exact map_add (modO n) (x j i w) (z j i w)

theorem got_prefix (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod C d 0 (x i))
    (h : m ∣ n) (ht : 0 ≤ t) (hf : ∀ i, W.HasTapMod C (d+t) m (x i)) :
    Gets W C d (tupleCut K B h t) (reduceTuple n W x) := by
  have h₀ := basal hx n
  unfold tupleCut tuple
  apply gets_all h₀
  intro j _
  rw [gets_pull hd h₀]
  change Gets W C d (cut K h t) (fun i w => modO n (x j i w))
  have hb : Gets W C d ⊥ (fun i w => modO n (x j i w)) :=
    gets_bot.mpr ((hx j).send_exact fun _ => (modO n).toAddMonoidHom)
  rw [cut,gets_pull hd hb,Gets,raw_tap ht,Probe.shift_tap,add_comm,← up_add]
  simp_rw [down_modO]
  exact (hf j).send_mod

theorem tested (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod C d 0 (x i))
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (h : B → ℝ) (ht : ∀ i, 0 ≤ h i)
    (y : B → W.Val (fun _ => 𝓞 K)) (hy : ∀ j, W.HasTapMod C (d+h j) 0 (y j))
    (he : ∀ i w j, e (reduceTuple n W x i w) j = modO n (y j i w)) :
    Gets W C d (flag e h) (reduceTuple n W x) := by
  have h₀ := basal hx n
  rw [flag,gets_pull hd h₀]
  have hb : Gets W C d ⊥ (fun i w => e (reduceTuple n W x i w)) := by
    apply (gets_pull (f := fun _ => e.toAddMonoidHom) hd h₀).mp
    rw [pull_bot]
    exact h₀
  unfold tuple
  apply gets_all hb
  intro j _
  rw [gets_pull hd hb,Gets,raw_tap (ht j),Probe.shift_tap,add_comm,← up_add]
  change W.Has _ (fun i w => e (reduceTuple n W x i w) j)
  simp_rw [he]
  exact (hy j).send_exact fun _ => (modO n).toAddMonoidHom

end Reserve
end OAI.NumberTheory.Beal.Jets
end
end FileGBCooling

section FileGBReserve
/-!
# 在原前缀的下一模数上读出共同容量

高阶探针的预算可以随世界与基底而变。储备坐标的模数只需覆盖旧前缀和当前增量。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Reserve
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic
open FlagOverlap (Gets gets_pull gets_all basal reduceTuple gets_cool surj_lower gets_lower)
open Capacity.Pull (common)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K B : Type} [Field K] [NumberField K] [Fintype B]
variable {C : Cut} {d H U : ℝ} {I : Sector}
variable {m l n : ℕ} [NeZero m] [NeZero l] [NeZero n]

theorem through (hm : m ∣ l) (hl : l ∣ n) (H : ℝ) :
    ((tupleCut K B hm H : BProbe L I (fun _ => B → ModO K l)).pull (FlagOverlap.lower hl)) =
    tupleCut K B (hm.trans hl) H := by
  rw [tupleCut,tupleCut,tuple,tuple,pull_finset_sup]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [cut,cut,pull_pull,pull_pull,pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change down hm i (down hl i (x j)) = down (hm.trans hl) i (x j)
  obtain ⟨a,ha⟩ := modO_surjective (x j)
  rw [← ha,down_modO,down_modO,down_modO]

theorem old_cap (hm : m ∣ n) (hH : 0 ≤ H) :
    (tupleCut K B hm H : BProbe L I (fun _ => B → ModO K n)).cap =
      Fintype.card B * (H * (Module.finrank ℚ K * Real.log m)) := by
  rw [tupleCut,BProbe.cap_tuple hH (fun _ => (le_tap hH).mp (cut_le hm hH))]
  simp only [cap_cut hm hH,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem extract (hm : m ∣ l) (hl : l ∣ n) (hu : 0 ≤ U) (huH : U ≤ H)
    (M A : BProbe L I (fun _ => B → ModO K n)) :
    ∃ Q : BProbe L I (fun _ => B → ModO K l),
      tupleCut K B hm H ≤ Q ∧ Q ≤ tupleCut K B hm H ⊔ tupleCut K B (dvd_refl l) U ∧
      Q.Ceil H ∧
      Q.pull (FlagOverlap.lower hl) = common (tupleCut K B (hm.trans hl) H) M A (tupleCut K B hl U) ∧
      Q.cap - (tupleCut K B hm H : BProbe L I (fun _ => B → ModO K l)).cap =
        increment (hm.trans hl) hl H U M A := by
  have hH := hu.trans huH
  let Z : BProbe L I (fun _ => B → ModO K n) := tupleCut K B (hm.trans hl) H
  let T : BProbe L I (fun _ => B → ModO K n) := tupleCut K B hl U
  let F := common Z M A T
  have hf : F ≤ tupleCut K B hl H := inf_le_right.trans
    (sup_le (prefix_mono _ _ hm hH le_rfl) (prefix_mono _ _ (dvd_refl _) hu huH))
  have hk : F.pull (integerMul l) = ⊥ :=
    le_bot_iff.mp ((pull_mono _ hf).trans_eq (prefix_clear hl H))
  have hc := (le_tap hH).mp (hf.trans (prefix_le hl hH))
  have hx (i : ι) (x : B → ModO K n) (h : FlagOverlap.lower hl i x = 0) : ∃ z, integerMul l i z = x := by
    choose z hz using fun j => down_ker hl i (x j) (congrFun h j)
    refine ⟨z,funext fun j => ?_⟩
    change l • z j = x j
    have hj := hz j
    change modO n l * z j = x j at hj
    rw [nsmul_eq_mul]
    rwa [map_natCast] at hj
  obtain ⟨Q,hq,hc'⟩ := exists_descend hH hc (FlagOverlap.lower hl) (surj_lower _ hl) (integerMul l) hk hx
  refine ⟨Q,?_,?_,hc',hq,?_⟩
  · rw [← pull_le_iff (FlagOverlap.lower hl) (surj_lower _ hl),hq,through]
    exact le_inf (le_inf le_sup_left le_sup_left) le_sup_left
  · rw [← pull_le_iff (FlagOverlap.lower hl) (surj_lower _ hl),hq,pull_sup,through,through]
    exact inf_le_right
  · rw [← cap_pull (FlagOverlap.lower hl) Q (surj_lower _ hl),hq,increment,old_cap hm hH,old_cap (hm.trans hl) hH]

variable {p : Nat.Primes} {b : Budget p} {P : Prism p K}
variable {D A : Type} [Fintype D] [Fintype A]
variable (G : Table p K D A) (T : Frame L P b) (hn : p.val^b.n ∣ n)
variable (q : B → D → A → ℕ) {x z : B → W.Val (fun _ => 𝓞 K)}

def sourceRows (H : ℝ) (I : Sector) :=
  tuple (fun i => G.bundle T I hn (q i) H)

theorem markers (hd : 0 ≤ d) (hH : 0 ≤ H) (hh : G.fits b (H+d))
    (hx : ∀ i, W.HasTapMod C d 0 (x i))
    (hp : ∀ j, W.Supplies C (G.bundle T C.J hn (q j) (H+d)) (fun i w => modO n (x j i w))) :
    Gets W C d (sourceRows G T hn q H C.J) (reduceTuple n W x) := by
  refine gets_all (basal hx _) fun j _ => ?_
  rw [gets_pull hd (basal hx n)]
  have h₀ : Gets W C d ⊥ (fun i w => modO n (x j i w)) :=
    FlagOverlap.gets_bot.mpr ((hx j).send_exact fun _ => (modO n).toAddMonoidHom)
  have h := gets_cool hd h₀ (hp j)
  rwa [G.bundle_drop T C.J hn (q j) hh hH hd] at h

theorem give (hm : m ∣ n) (hl : l ∣ n)
    (hd : 0 ≤ d) (hH : 0 ≤ H) (hh : G.fits b (H+d))
    (hx : ∀ i, W.HasTapMod C d 0 (x i)) (hz : ∀ i, W.HasTapMod C d 0 (z i))
    (hp : ∀ j, W.Supplies C (G.bundle T C.J hn (q j) (H+d)) (fun i w => modO n (x j i w)))
    (hxm : ∀ i, W.HasTapMod C (d+H) m (x i)) (hzm : ∀ i, W.HasTapMod C (d+H) m (z i))
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (h : B → ℝ) (ht : ∀ i, 0 ≤ h i)
    (y : B → W.Val (fun _ => 𝓞 K)) (hy : ∀ j, W.HasTapMod C (d+h j) 0 (y j))
    (he : ∀ i w j, e (reduceTuple n W (x+z) i w) j = modO n (y j i w)) :
    Gets W C d (common (tupleCut K B hm H) (sourceRows G T hn q H C.J) (flag e h)
      (tupleCut K B hl U)) (reduceTuple n W z) := by
  have ha := tested (x := x+z) hd (fun i => (hx i).add (hz i)) e h ht y hy he
  rw [reduce_add] at ha
  exact shared (got_prefix hd hx hm hH hxm) (got_prefix hd hz hm hH hzm)
    (markers G T hn q hd hH hh hx hp) ha

theorem transfer (C : Cut) (hm : m ∣ l) (hl : l ∣ n)
    (hd : 0 ≤ d) (hu : 0 ≤ U) (huH : U ≤ H) (hh : G.fits b (H+d))
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (h : B → ℝ) (ht : ∀ i, 0 ≤ h i) :
    ∃ Q : BProbe L C.J (fun _ => B → ModO K l),
      tupleCut K B hm H ≤ Q ∧ Q ≤ tupleCut K B hm H ⊔ tupleCut K B (dvd_refl l) U ∧
      Q.Ceil H ∧
      Q.cap - Fintype.card B * (H * (Module.finrank ℚ K * Real.log m)) =
        increment (hm.trans hl) hl H U (sourceRows G T hn q H C.J) (flag e h) ∧
      ∀ {W : World L} {x z : B → W.Val (fun _ => 𝓞 K)},
        (∀ i, W.HasTapMod C d 0 (x i)) → (∀ i, W.HasTapMod C d 0 (z i)) →
        (∀ j, W.Supplies C (G.bundle T C.J hn (q j) (H+d)) (fun i w => modO n (x j i w))) →
        (∀ i, W.HasTapMod C (d+H) m (x i)) → (∀ i, W.HasTapMod C (d+H) m (z i)) →
        ∀ y : B → W.Val (fun _ => 𝓞 K), (∀ j, W.HasTapMod C (d+h j) 0 (y j)) →
        (∀ i w j, e (reduceTuple n W (x+z) i w) j = modO n (y j i w)) →
        Gets W C d Q (reduceTuple l W z) := by
  have hH := hu.trans huH
  obtain ⟨Q,h₀,h₁,h₂,h₃,h₄⟩ := extract hm hl hu huH (sourceRows G T hn q H C.J) (flag e h)
  rw [old_cap hm hH] at h₄
  refine ⟨Q,h₀,h₁,h₂,h₄,?_⟩
  intro W x z hx hz hp hxm hzm y hy he
  rw [← gets_lower hd hz hl,h₃]
  exact give G T hn q (hm.trans hl) hl hd hH hh hx hz hp hxm hzm e h ht y hy he

end OAI.NumberTheory.Beal.Jets.Reserve
end
end FileGBReserve

section FileGBCoupled
/-!
# 含公共前缀和储备的多行有限位估计

仍在原整数环计算差分。读数本身只在增加本次幂后的新前缀上定义。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset Sum
open ProbeCalculus.BProbe
open FlagOverlap (Gets reduceTuple)
open Goldbach.Cubic.Period.Family

variable {B E D : Type} [Fintype B] [Fintype E] [Fintype D] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {C : Cut} {N r c j m k l z : ℕ} [NeZero l] [NeZero z]
variable {P : Prism v.resPrime K} {t a : B → ℝ} {U H R d : ℝ}

def test (c : ℕ) (x : B ⊕ B → W.Val (fun _ => 𝓞 K)) (b : B ⊕ B) :
    W.Val (fun _ => 𝓞 K) := fun i w => M.shift (𝓞 K) c (fun j => x j i w) b

theorem test_reduce (c n : ℕ) (x : B ⊕ B → W.Val (fun _ => 𝓞 K)) :
    ∀ i w b, M.shift (ModO K n) c (reduceTuple n W x i w) b = modO n (M.test c x b i w) :=
  fun i w b => (M.direct (modO n).toAddMonoidHom (fun j => x j i w) c b).symm

variable (u : B → E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
variable (J : Mesh v.resPrime N D)

def family (b : B) := marks (u b) J (q b)

theorem family_bound (h : ∀ i, ∑ e, q i e ≤ r) :
    ∀ i d z, family u q J i d z ≤ r := by
  intro i d z
  refine le_trans ?_ (h i)
  unfold family marks Mesh.orders
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs <;> simp

variable {b : Budget v.resPrime} {T : Frame L.series P b}
variable {n : ℕ} [NeZero n]

theorem marked_inputs (hr : Ready T) (hn : v.resPrime.val^b.n ∣ n)
    (hh : (actual v J).fits b (H+d)) (hl : (actual v J).legal b) (hb : 2*r ≤ b.n)
    (hQ : ∀ i, ∑ e, q i e ≤ r) (hm : ∀ i, onMesh (u i) J)
    {x : B ⊕ B → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i, W.HasTapMod C d 0 (x i))
    (hs : ∀ i, markedOn (u i) (q i) L W C hr.pos (H+d) (x (inl i))) :
    ∀ i, W.Supplies C ((actual v J).bundle T C.J hn (extend (family u q J) i) (H+d))
      (fun j w => modO n (x i j w)) := by
  intro i
  cases i with
  | inl i =>
    exact give (u i) (q i) J hr hn (hm i) hh hl
      ((Nat.mul_le_mul_left 2 (hQ i)).trans hb) (hx _) (hs i)
  | inr i =>
    apply (actual v J).from_cells hn _ _ (hx _)
    intro e z
    change W.Supplies C (T.jet C.J ((actual v J).pos e z) 0
      ((actual v J).rect b (H+d) e)) (T.push W (x (inr i)))
    rw [T.jet_zero _ (hl e z),World.supplies_bot]
    exact World.has_tap.mpr ⟨(hx (inr i)).typed.map (fun j t => T.global j t),
      (hx (inr i)).floor.map (fun j t => T.global j t)⟩

set_option maxHeartbeats 750000 in
theorem coupled (av : Available v P) (L : ScaledModel v κ) (hκ : 0 < κ) (C : Cut)
    (hl : l ∣ z)
    (hm : v.resPrime.val^m ∣ l) (hk : v.resPrime.val^m * v.resPrime.val^k ∣ z)
    (hg : Nat.gcd l (v.resPrime.val^m * v.resPrime.val^k) ∣ v.resPrime.val^m)
    (hR : (actual v J).Rate P c R) (hc : 0 < c) (hr : 1 ≤ r)
    (hQ : ∀ i, ∑ e, q i e ≤ r) (hJ : ∀ i, onMesh (u i) J)
    (h0 : ∀ i, 0 ≤ t i) (hu : ∀ i, a i ≤ U)
    (hp : ∀ i j, M.rank i < M.rank j → a i ≤ t j)
    (hbase : ∀ i, ((r:ℝ)+j)*R ≤ a i-t i) (htop : ((r:ℝ)+j)*R ≤ U)
    (hup : ((r:ℝ)+m)*R ≤ H-U) (hdown : r+⌈R*U⌉₊ ≤ k) (hd : 0 ≤ d) :
    ∃ Q : BProbe L.series C.J (fun _ => B ⊕ B → ModO K z),
      tupleCut K (B ⊕ B) hl H ≤ Q ∧
      Q ≤ tupleCut K (B ⊕ B) hl H ⊔ tupleCut K (B ⊕ B) (dvd_refl z) U ∧ Q.Ceil H ∧
      M.price (actual v J) P (family u q J) c j t ≤
        Q.cap - Fintype.card (B ⊕ B) * (H * (Module.finrank ℚ K * Real.log l)) ∧
      ∀ {W : World L.series} {x y : B ⊕ B → W.Val (fun _ => 𝓞 K)},
        (∀ i, W.HasTapMod C d 0 (x i)) → (∀ i, W.HasTapMod C d 0 (y i)) →
        (∀ i, W.HasTapMod C (d+H) l (x i)) → (∀ i, W.HasTapMod C (d+H) l (y i)) →
        (∀ i, markedOn (u i) (q i) L W C hκ (H+d) (x (inl i))) →
        (∀ i, W.HasTapMod C (d+height U t i) 0 (M.test (c^j) (x+y) i)) →
        Gets W C d Q (reduceTuple z W y) := by
  have hU := (mul_nonneg (by positivity) hR.pos.le).trans htop
  have hUH : U ≤ H := sub_nonneg.mp ((mul_nonneg (by positivity) hR.pos.le).trans hup)
  have hH := hU.trans hUH
  obtain ⟨b,hfit,hlegal,hb⟩ := (actual v J).sized (add_nonneg hH hd) r
  obtain ⟨T,hT⟩ := choose_ready av L hκ b
  let n := v.resPrime.val^b.n*z
  haveI : NeZero n := ⟨by unfold n; exact mul_ne_zero (pow_ne_zero _ v.resPrime.prop.ne_zero) (NeZero.ne _)⟩
  have hn : v.resPrime.val^b.n ∣ n := dvd_mul_right ..
  have hz : z ∣ n := dvd_mul_left ..
  have ht : ∀ i, 0 ≤ height U t i
    | inl _ => hU
    | inr i => h0 i
  obtain ⟨Q,ho,hc',hq,he,hs⟩ := Reserve.transfer (actual v J) T hn (extend (family u q J))
    C hl hz hd hU hUH hfit (M.shift (ModO K n) (c^j)) (height U t) ht
  refine ⟨Q,ho,hc',hq,?_,?_⟩
  · rw [he]
    exact M.cost (actual v J) T C.J hn (hl.trans hz) hz hm hk hg hR hc hr
      (family_bound u q J hQ) h0 hu hp hbase htop hup hdown
      ⟨(actual v J).restrict hfit hH (le_add_of_nonneg_right hd),hlegal,hb⟩
  · intro W x y hx hy hxl hyl hxm hyt
    exact hs hx hy (marked_inputs u q J hT hn hfit hlegal hb hQ hJ hx hxm) hxl hyl _
      hyt (M.test_reduce (c^j) n (x+y))

end Goldbach.Arithmetic.Mixer
end
end FileGBCoupled

section FileGBStatement
/-!
# 一组素数上实际执行的有权读数

截断值 A 可包含判别式的全部素因子、增长素数和行缩放素数。
增长素数的全部幂被排除。缩放量的有限项之和由一个有理素数精确给出。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Book
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Family LatticeData
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def above (H : Finset ℕ) := H.biUnion (pPlaces K)

def big (A T : ℕ) := (Iic T).filter (fun p => p.Prime ∧ A < p)

def small (A p : ℕ) := (Iic A).filter (fun q => q.Prime ∧ q ≠ p)

def run (A p T : ℕ) := big A T ∪ small A p

def enum (V : Finset (FinPlace K)) (i : Fin V.card) :=
  ((V.equivFin).symm i).val

variable {K} {H : Finset ℕ} {v : FinPlace K} {A p T : ℕ}

theorem above_iff : v ∈ above K H ↔ v.resPrime.val ∈ H := by
  simp [above,mem_biUnion]

theorem fibers (H : Finset ℕ) (q : FinPlace K → ℝ) :
    ∑ v ∈ above K H, v.place.weight * q v =
      ∑ p ∈ H, ∑ v ∈ pPlaces K p, v.place.weight * q v := by
  apply Finset.sum_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ h k => ne ((mem_pPlaces.mp h).symm.trans (mem_pPlaces.mp k))

omit [NumberField K] in
theorem sum_enum (V : Finset (FinPlace K)) (q : FinPlace K → ℝ) :
    ∑ i, q (enum K V i) = ∑ v ∈ V, q v := by
  refine (Equiv.sum_comp V.equivFin.symm (fun v => q v.val)).trans ?_
  exact Finset.sum_attach V q

theorem prime_above (H : Finset ℕ) (q : ℕ → ℝ) (hp : ∀ p ∈ H, Nat.Prime p) :
    ∑ v ∈ above K H, v.place.weight * q v.resPrime.val = ∑ p ∈ H, q p := by
  rw [fibers H (fun v : FinPlace K => q v.resPrime.val)]
  refine Finset.sum_congr rfl fun p h => ?_
  have hs : ∑ v ∈ pPlaces K p, v.place.weight = 1 := sum_weight_pPlaces K ⟨p,hp p h⟩
  calc
    _ = ∑ v ∈ pPlaces K p, v.place.weight * q p := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [mem_pPlaces.mp hv]
    _ = q p := by rw [← Finset.sum_mul,hs,one_mul]

theorem prime_run (q : ℕ) (h : q ∈ run A p T) : q.Prime := by
  rcases mem_union.mp h with h|h
  · exact (mem_filter.mp h).2.1
  · exact (mem_filter.mp h).2.1

theorem run_iff (hA : p ≤ A) (hT : A ≤ T) {q : ℕ} :
    q ∈ run A p T ↔ q.Prime ∧ q ≠ p ∧ q ≤ T := by
  simp only [run,big,small,mem_union,mem_filter,mem_Iic]
  constructor
  · rintro (⟨h,hq,ha⟩|⟨h,hq,hn⟩) <;> exact ⟨hq,by omega,by omega⟩
  · rintro ⟨hq,hn,h⟩
    rcases le_or_gt q A with ha|ha
    · exact Or.inr ⟨ha,hq,hn⟩
    · exact Or.inl ⟨h,hq,ha⟩

theorem weight (K : Type) [Field K] [NumberField K] (A p T : ℕ) :
    ∑ v ∈ above K (run A p T), v.place.weight = ((run A p T).card:ℝ) := by
  simpa using prime_above (K := K) (run A p T) (fun _ => 1) prime_run

theorem log_base (c : Nat.Primes) (v : FinPlace K) :
    -Real.log (v.abv c.val) = if v.resPrime.val = c.val then Real.log c.val else 0 := by
  by_cases he : v.resPrime.val = c.val
  · rw [ite_eq_left he,← he,v.abv_resPrime,Real.log_inv,neg_neg]
  have hd : ¬ v.resPrime.val ∣ c.val := fun h => he ((Nat.dvd_prime c.prop).mp h |>.resolve_left
    v.resPrime.prop.ne_one)
  have hv : v.abv (c.val:K) = 1 := by
    simpa using (v.abv_eq_one_iff (c.val:𝓞 K)).mpr (by rwa [v.natCast_mem])
  rw [ite_eq_right he,hv,Real.log_one,neg_zero]

theorem scaling (K : Type) [Field K] [NumberField K] (c : Nat.Primes)
    (hc : c.val ∈ run A p T) :
    ∑ v ∈ above K (run A p T), v.place.weight * (-Real.log (v.abv c.val)) = Real.log c.val := by
  simp_rw [log_base c]
  rw [prime_above (K := K) (run A p T) (fun q => if q = c.val then Real.log c.val else 0) prime_run]
  simp [hc]

theorem split_sum (q : FinPlace K → ℝ) (A p T : ℕ) :
    ∑ v ∈ above K (run A p T), v.place.weight * q v =
      localSum A T q +
        ∑ i, (enum K (above K (small A p)) i).place.weight * q (enum K (above K (small A p)) i) := by
  have hd : Disjoint (big A T) (small A p) := by
    refine disjoint_left.mpr fun x h k => ?_
    exact (mem_filter.mp h).2.2.not_ge (mem_Iic.mp (mem_filter.mp k).1)
  rw [sum_enum (above K (small A p)) (fun v => v.place.weight * q v)]
  rw [fibers,fibers,run,Finset.sum_union hd]
  rfl

end Goldbach.Cubic.Period.Book
end

noncomputable section
namespace Goldbach.Cubic.Period.Book
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open Family LatticeData
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {E : Type} [Fintype E]
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (R : ∀ v : FinPlace K, Prism v.resPrime K)
variable (F : FormData K) (p : ℕ)

def data : Reading K :=
  let V := above K (small F.cutoff p)
  let z := enum K V
  ledger L R z (fun i => (z i).place.weight) F

def total (H : Finset ℕ) : (FinPlace K → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ v ∈ above K H, v.place.weight * f v
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_left_comm .. 

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem total_const (A p T : ℕ) (x : ℝ) :
    total (K := K) (run A p T) (fun _ => x) = (run A p T).card * x := by
  change ∑ v ∈ above K (run A p T), v.place.weight * x = _
  rw [← Finset.sum_mul,weight]

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem total_multiplier {A T p : ℕ} (c : Nat.Primes) (hc : c.val ∈ run A p T) (j : ℕ) (x : ℝ) :
    total (K := K) (run A p T) (fun v => j * (-Real.log (v.abv c.val)) * x) =
      j * Real.log c.val * x := by
  change ∑ v ∈ above K (run A p T), v.place.weight * ((j:ℝ)*(-Real.log (v.abv c.val))*x) = _
  rw [← scaling K c hc,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem realize {T : ℕ} (x : ℝ) (u : E → Band Gal(K/ℚ)) (a : E → ℕ)
    (ha : ∀ i, (u i).amp = a i) (hs : ∀ q, (L q x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ q : ℕ, q.Prime → F.cutoff < q → ¬ (q:ℤ) ∣ discr K) :
    total (run F.cutoff p T) (amount L R x u a) =
      (data L R F p).J x u + width u * depth u / Fintype.card Gal(K/ℚ) := by
  let V := above K (small F.cutoff p)
  let z := enum K V
  change (∑ v ∈ above K (run F.cutoff p T), v.place.weight * amount L R x u a v) =
    (ledger L R z (fun i => (z i).place.weight) F).J x u + _
  rw [split_sum,LatticeData.full u a L R z (fun i => (z i).place.weight) F x ha hs ht hd,sub_add_cancel]

end Goldbach.Cubic.Period.Book
end

/-!
# 读数对每一个旧前缀均可实施

同一布局和步长适用于全部被选有限位、全部标签右移和全部旧前缀。
-/

noncomputable section
namespace Goldbach.Arithmetic.Schedule
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset Sum
open ProbeCalculus.BProbe
open FlagOverlap (Gets reduceTuple)
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period.Family
open Goldbach.Cubic.Period.LatticeData (rotate)
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {v : FinPlace K} {κ : ℝ} {R : ℝ} {r j : ℕ} {δ : B → ℝ}

instance prior_ne (S : Finset Nat.Primes) (k a : ℕ) : NeZero (prior S k a) :=
  ⟨(prior_pos S k a).ne'⟩

namespace Layout
variable {M : Mixer B} (A : Layout M R r j δ)

def stepSize := r+⌈R*A.U⌉₊+1

def ceiling (a : ℕ) := A.U + ((r:ℝ)+↑(a*A.stepSize))*R

theorem rise (a : ℕ) : ((r:ℝ)+↑(a*A.stepSize))*R ≤ A.ceiling a-A.U := by
  rw [ceiling,add_sub_cancel_left]

theorem clearing : r+⌈R*A.U⌉₊ ≤ A.stepSize := Nat.le_succ _

theorem preserves (hR : 0 < R) (hr : 1 ≤ r) (i k : B) (h : M.rank i < M.rank k) :
    A.t i < A.t k := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  exact lt_of_lt_of_le (sub_pos.mp (lt_of_lt_of_le (by positivity) (A.gap i))) (A.prev i k h)

end Layout

variable (M : Mixer B) (S : Finset Nat.Primes) (A : Layout M R r j δ)
variable (a : ℕ) (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
variable (L : ScaledModel v κ) (hk : 0 < κ) (C : Cut) (d : ℝ) (c : ℕ)

structure Acquired (price : ℝ) where
  probe : BProbe L.series C.J (fun _ => B ⊕ B → ModO K (prior S A.stepSize (a+1)))
  known : tupleCut K (B ⊕ B) (prior_dvd S A.stepSize a) (A.ceiling a) ≤ probe
  upper : probe ≤ tupleCut K (B ⊕ B) (prior_dvd S A.stepSize a) (A.ceiling a) ⊔
    tupleCut K (B ⊕ B) (dvd_refl _) A.U
  ceil : probe.Ceil (A.ceiling a)
  gain : price ≤ probe.cap - Fintype.card (B ⊕ B) *
    (A.ceiling a * (Module.finrank ℚ K * Real.log (prior S A.stepSize a)))
  supplied : ∀ {W : World L.series} {x y : B ⊕ B → W.Val (fun _ => 𝓞 K)},
    (∀ i, W.HasTapMod C d 0 (x i)) → (∀ i, W.HasTapMod C d 0 (y i)) →
    (∀ i, W.HasTapMod C (d+A.ceiling a) (prior S A.stepSize a) (x i)) →
    (∀ i, W.HasTapMod C (d+A.ceiling a) (prior S A.stepSize a) (y i)) →
    (∀ i, markedOn u (q i) L W C hk (A.ceiling a+d) (x (inl i))) →
    (∀ i, W.HasTapMod C (d+Mixer.height A.U A.t i) 0 (M.test (c^j) (x+y) i)) →
    Gets W C d probe (reduceTuple _ W y)

variable {N : ℕ} {D : Type} [Fintype D] (J : Mesh v.resPrime N D)
variable (P : Prism v.resPrime K)

theorem acquire (av : Available v P) (hp : v.resPrime ∈ S) (hd : 0 ≤ d)
    (hR : (actual v J).Rate P c R) (hc : 0 < c) (hr : 1 ≤ r)
    (hQ : ∀ i, ∑ e, q i e ≤ r) (hJ : onMesh u J) :
    Nonempty (Acquired M S A a u q L hk C d c
      (M.price (actual v J) P (fun i => marks u J (q i)) c j A.t)) := by
  obtain ⟨hm,hn,hg⟩ := step S A.stepSize a hp
  obtain ⟨Q,h₁,h₂,h₃,h₄,h₅⟩ := M.coupled (fun _ => u) q J av L hk C
    (prior_dvd S A.stepSize a) hm hn hg hR hc hr hQ (fun _ => hJ)
    A.bot A.high A.prev A.gap A.top (A.rise a) A.clearing hd
  exact ⟨⟨Q,h₁,h₂,h₃,h₄,h₅⟩⟩

end Goldbach.Arithmetic.Schedule
end

/-!
# 对真实多行容量先取标签平均再求和

所有素点共用同一右平移。单行输入与输出的标量接触分别回到同一 Reading。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (P : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
variable (c j : ℕ) (t : B → ℝ)

def volumeFee := ∑ i, width (withOrders u (M.column q i)) * t i

def depthSum := ∑ i, depth (withOrders u (q i))

def bill (v : FinPlace K) (z : Gal(K/ℚ)) :=
  let _ := (L v.resPrime x).sized
  M.price (actual v (L v.resPrime x).mesh) (P v) (fun i =>
    marks (rotate u z) (L v.resPrime x).mesh (q i)) c j t

def assessed (v : FinPlace K) :=
  (∑ z, M.bill L P x u q c j t v z) / (Fintype.card Gal(K/ℚ):ℝ)

theorem actual_fee (hs : Arch.DisjointTags u) (hL : ∀ p, (L p x).covers u)
    (v : FinPlace K) (z : Gal(K/ℚ)) :
    M.bill L P x u q c j t v z =
      M.volumeFee u q t +
      ((∑ i, value v (P v) (L v.resPrime x) u (M.column q i) z) -
        ∑ i, value v (P v) (L v.resPrime x) u (q i) z) +
      j * (-Real.log (v.abv c)) * depthSum u q := by
  let _ := (L v.resPrime x).sized
  exact M.charge_eq v (L v.resPrime x).mesh (rotate u z) q (P v)
    (column_rotate u z hs) (hL _) c j t

theorem one_fee (hs : Arch.DisjointTags u) (hL : ∀ p, (L p x).covers u)
    (v : FinPlace K) :
    M.assessed L P x u q c j t v =
      M.volumeFee u q t +
      ((∑ i, amount L P x u (M.column q i) v) - ∑ i, amount L P x u (q i) v) +
      j * (-Real.log (v.abv c)) * depthSum u q := by
  have hn : (Fintype.card Gal(K/ℚ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [assessed,M.actual_fee L P x u q c j t hs hL v,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_div,sub_div,
    mul_div_cancel_left₀ _ hn,amount,averaged,← Finset.sum_div]
  congr 3 <;> rw [Finset.sum_comm]

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (P : ∀ v : FinPlace K, Prism v.resPrime K) (F : FormData K) (p : ℕ) (x : ℝ)
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ) {T : ℕ}

def recorded (D : Reading K) (x : ℝ) (u : E → Band Gal(K/ℚ)) (a : E → ℕ) :=
  D.J x (withOrders u a) + width (withOrders u a) * depth (withOrders u a) /
    Fintype.card Gal(K/ℚ)

theorem sum_fees (hL : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K) :
    Book.total (Book.run F.cutoff p T) (fun v => ∑ i, amount L P x u (q i) v) =
      ∑ i, recorded (Book.data L P F p) x u (q i) := by
  have he : (fun v => ∑ i, amount L P x u (q i) v) = ∑ i, amount L P x u (q i) := by
    funext v
    rw [Finset.sum_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Book.realize L P F p x (withOrders u (q i)) (q i) (fun _ => rfl) hL ht hd

theorem report (hs : Arch.DisjointTags u) (hL : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (c : Nat.Primes) (hc : c.val ∈ Book.run F.cutoff p T) (j : ℕ) (t : B → ℝ) :
    Book.total (Book.run F.cutoff p T) (M.assessed L P x u q c.val j t) =
      (Book.run F.cutoff p T).card * M.volumeFee u q t +
      ((∑ i, recorded (Book.data L P F p) x u (M.column q i)) -
        ∑ i, recorded (Book.data L P F p) x u (q i)) +
      j * Real.log c.val * depthSum u q := by
  have he : M.assessed L P x u q c.val j t =
      (fun _ => M.volumeFee u q t) +
      ((fun v => ∑ i, amount L P x u (M.column q i) v) -
        (fun v => ∑ i, amount L P x u (q i) v)) +
      (fun v : FinPlace K => j * (-Real.log (v.abv c.val)) * depthSum u q) :=
    funext (M.one_fee L P x u q _ j t hs hL)
  rw [he,map_add,map_add,map_sub,Book.total_const,Book.total_multiplier c hc,
    sum_fees L P F p x u (M.column q) hL ht hd,sum_fees L P F p x u q hL ht hd]

end Goldbach.Arithmetic.Mixer
end
end FileGBStatement
