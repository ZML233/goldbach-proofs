import Conjectures.Erdos.Oai14OrderTriple.Shadows
import Conjectures.Erdos.Oai14OrderTriple.TreePrice
import Conjectures.Erdos.Oai14OrderTriple.Trees

/-
SPDX-License-Identifier: Apache-2.0
The digit account over the base primes and the selected auxiliary factor.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
namespace Sites
variable (S : Sites K D) {m n a d : ℕ}

def lengths (q d a : ℕ) : S.union.ι → ℕ :=
  Sum.elim (fun i => S.base.m i * a * q) (fun j => if j = S.choice then d else 0)

lemma left (i : S.base.ι) :
    S.lengths q d a (Sum.inl i) = S.base.m i * a * q := rfl

lemma right : S.lengths q d a (Sum.inr S.choice) = d := by
  change (if S.choice = S.choice then d else 0) = d
  simp

lemma legal (q : ℕ) (hd : 2^T.height ∣ d) (ha : 2^T.height ∣ a) :
    Readout.Counts S.union T (S.lengths q d a) := by
  constructor
  rintro (i|j)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _
  · change _ ∣ if j = S.choice then d else 0
    split <;> simp [hd]

lemma leaf_base (i : S.base.ι) (l : T.Loc) (ha : 2^T.height ∣ a) :
    T.count (S.lengths q d a (.inl i)) l = S.base.m i * T.count a l * q := by
  have hv := (pow_dvd_pow (2:ℕ) (T.depth_le l)).trans ha
  rw [left,Layout.count,Layout.count]
  generalize S.base.m i = b
  obtain ⟨m,rfl⟩ := hv
  have hpos : 0 < 2^T.depth l := by positivity
  rw [Nat.mul_div_cancel_left _ hpos,← Nat.mul_assoc,mul_comm b, Nat.mul_assoc,
    Nat.mul_assoc,Nat.mul_div_cancel_left _ hpos,Nat.mul_assoc]

def baseWidth (a : ℕ) := start S.aux + a*log D

lemma log_aux : log (Nat.card (Res S.aux)) = 2*finrank ℚ K * start S.aux := by
  rw [start,Nat.card_eq_fintype_card,mul_div_cancel₀ _ (by
    have he : 0 < finrank ℚ K := Module.finrank_pos
    positivity)]

lemma total (a : ℕ) (hq : q=2*d) :
    Readout.volume S.union (S.lengths q d a) = q * finrank ℚ K * S.baseWidth a := by
  let f (i : S.base.ι) := log (Nat.card (S.base.k i)) * (S.base.m i*a*q:ℕ)
  let g (j : S.primeBase.ι) := log (Nat.card (S.primeBase.k j)) *
    ((if j = S.choice then d else 0:ℕ):ℝ)
  have hf : ∑ i, f i = (finrank ℚ K:ℝ)*log D*a*q := by
    rw [← S.base.log_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    push_cast
    ring
  have hg : ∑ j, g j = log (Nat.card (Res S.aux))*d := by
    rw [Finset.sum_eq_single_of_mem S.choice (Finset.mem_univ _)]
    · simp [g,aux,Low.k]
    · exact fun j _ hj => by simp [g,hj]
  change ∑ i : S.base.ι ⊕ S.primeBase.ι,
    log (Nat.card (S.union.k i)) * (S.lengths q d a i) = _
  rw [Fintype.sum_sum_type]
  change ∑ i, f i + ∑ j, g j = _
  rw [hf,hg,S.log_aux,baseWidth,hq]
  push_cast
  ring

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The first digits recover the ordinary residue class, and the remaining auxiliary digits recover the shaped vector.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
namespace Sites
variable (S : Sites K D) {m n a d : ℕ}

abbrev Letter (q d a : ℕ) := (Fin d → Res S.aux) × (Fin q → ModO K (D^a))

instance letters_finite : Finite (S.Letter q d a) := by
  have : NeZero (D^a) := ⟨pow_ne_zero _ (zero_lt_one.trans S.base.gt).ne'⟩
  unfold Letter
  infer_instance

def signal (s : Code S.aux D q d) (z : S.Letter q d a) :=
  (D:𝓞 K)^a • s.sig z.1 + (fun j => ModO.rep (RingOfIntegers.basis K) (z.2 j))

lemma signal_mod (s : Code S.aux D q d) (z : S.Letter q d a) (j : Fin q) :
    modO (D^a) (S.signal s z j) = z.2 j := by
  rw [signal,Pi.add_apply,Pi.smul_apply,smul_eq_mul, map_add,ModO.modO_rep,
    ← Nat.cast_pow,map_mul,map_natCast,ModO.cast_self,zero_mul,zero_add]

def projected (s : Code S.aux D q d) (z : S.Letter q d a) := s.M *ᵥ S.signal s z

lemma ordinary (s : Code S.aux D q d) {x y : S.Letter q d a}
    (hl : ∀ i j, S.projected s x j - S.projected s y j ∈ S.base.prime i ^ (S.base.m i*a)) :
    x.2 = y.2 := by
  have hm : ∀ j, (D:𝓞 K)^a ∣ (s.M *ᵥ (S.signal s x - S.signal s y)) j := by
    intro j
    rw [mulVec_sub,Pi.sub_apply,dvd_power S.base]
    exact fun i => hl i j
  funext j
  rw [← S.signal_mod s x,← S.signal_mod s y,← sub_eq_zero,← map_sub,modO_eq_zero,Nat.cast_pow]
  exact s.lift _ _ hm j

lemma auxiliary (s : Code S.aux D q d) {x y : S.Letter q d a}
    (hd : d ≤ q) (hl : x.2 = y.2)
    (hu : ∀ j : Fin q, j.val < d → Res.red S.aux (S.projected s x j) =
      Res.red S.aux (S.projected s y j)) : x.1 = y.1 := by
  have h₀ : Res.red S.aux (D:𝓞 K) ≠ 0 := mt (Res.red_eq_zero _).mp S.aux_unit
  funext j
  have h := hu (Fin.castLE hd j) j.isLt
  simp only [projected,signal,mulVec_add,mulVec_smul,hl,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,map_pow,s.target,Fin.val_castLE,Fin.isLt,↓reduceDIte,
    Fin.eta,add_left_inj] at h
  exact mul_left_cancel₀ (pow_ne_zero _ h₀) h

lemma separate [NeZero q] (s : Code S.aux D q d) {x y : S.Letter q d a} (hd : d ≤ q)
    (hl : ∀ (i : S.union.ι) j, j < S.lengths q d a i →
      splice S.union i (S.projected s x) j = splice S.union i (S.projected s y) j) :
    x = y := by
  have h₂ := S.ordinary s (x:=x) (y:=y) fun i =>
    recover_low S.union (Sum.inl i) (m:=S.base.m i*a) (hl (.inl i))
  refine Prod.ext (S.auxiliary s hd h₂ (fun j hj => ?_)) h₂
  have h := hl (.inr S.choice) j (by rwa [S.right])
  exact (recover_top S.union (.inr S.choice) _ j).symm.trans
    (h.trans (recover_top S.union (.inr S.choice) _ j))

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The input alphabet at a leaf has its prescribed fraction of the total log size.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
namespace Sites
variable (S : Sites K D) {m n a d : ℕ}

variable (s : Code S.aux D q d)

include S in
lemma nonzero (a : ℕ) : NeZero (D^a) :=
  ⟨pow_ne_zero _ (zero_lt_one.trans S.base.gt).ne'⟩

def leaf (a : ℕ) : Leaf K q :=
  letI := S.nonzero a
  letI := Fintype.ofFinite (ModO K (D^a))
  ⟨S.Letter q d a, S.signal s⟩

lemma size_letter (a : ℕ) :
    log (Fintype.card (S.leaf s a).α) =
      d*log (Nat.card (Res S.aux)) + q*(finrank ℚ K*(a*log D)) := by
  let := S.nonzero a
  rw [← Nat.card_eq_fintype_card]
  change log (Nat.card (S.Letter q d a)) = _
  unfold Letter
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,ModO.card]
  push_cast
  have hD : (0:ℝ) < D := by exact_mod_cast zero_lt_one.trans S.base.gt
  have hres : (0:ℝ) < Nat.card (Res S.aux) := by exact_mod_cast Nat.card_pos
  rw [log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

lemma share_len (q d a : ℕ) (l : T.Loc) (ha : 2^T.height ∣ a) :
    S.lengths q (T.count d l) (T.count a l) =
      fun i => T.count (S.lengths q d a i) l := by
  funext i
  rcases i with i|j
  · rw [S.left,S.leaf_base i l ha]
  · change (if j = S.choice then T.count d l else 0) =
      T.count (if j = S.choice then d else 0) l
    split <;> simp [Layout.count]

lemma width_leaf (l : T.Loc) (s : Code S.aux D q (T.count d l)) [NeZero q]
    (hq : q = 2*d) (hd : 2^T.height ∣ d) (ha : 2^T.height ∣ a) :
    (S.leaf s (T.count a l)).width = T.share l * S.baseWidth a := by
  have he : 0 < finrank ℚ K := Module.finrank_pos
  have hp := NeZero.pos q
  rw [Leaf.width,S.size_letter,S.log_aux,Readout.total_slots l hd,
    Readout.total_slots l ha,baseWidth,div_eq_iff (by positivity),hq]
  push_cast
  ring

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The extra norm allowance accommodates the complete set of low representatives.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
def cell (K : Type) [Field K] [NumberField K] := ModO.repConstant (RingOfIntegers.basis K)
lemma cell_pos : 0 ≤ cell K := ModO.repConstant_nonneg _

lemma power_scaled {x y : Fin q → 𝓞 K} {B' R : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R)
    (h : ∀ i σ, ‖embO σ (x i)‖+B ≤ R * (‖embO σ (y i)‖+B')) :
    power B x ≤ R^2 * power B' y := by
  simp only [power,Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add,mul_one,← mul_pow]
  exact add_le_add (one_le_pow₀ hR) (pow_le_pow_left₀ (by positivity) (h i σ) _)

namespace Sites
variable (S : Sites K D) {d a : ℕ} (s : Code S.aux D q d)
include S in
lemma factor_ge (a : ℕ) : (1:ℝ) ≤ (D:ℝ)^a := one_le_pow₀ (by exact_mod_cast S.base.gt.le)

lemma cell_bound (y : S.Letter q d a) (i : Fin q) (σ : K →+* ℂ) :
    ‖embO σ (S.signal s y i)‖ ≤ (D:ℝ)^a * (‖embO σ (s.sig y.1 i)‖ + cell K) := by
  let := S.nonzero a
  have hm := ModO.norm_rep_le (RingOfIntegers.basis K) (y.2 i) σ
  rw [Nat.cast_pow,mul_comm] at hm
  rw [signal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,map_natCast]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_natCast,mul_add]
  exact add_le_add le_rfl hm

lemma level_power (hB : 0 ≤ B) (a : ℕ) :
    𝔼 z, power B ((S.leaf s a).sig z) ≤
      ((D:ℝ)^a)^2 * 𝔼 x, power (cell K+B) (s.sig x) := by
  let := S.nonzero a
  let := Fintype.ofFinite (ModO K (D^a))
  change 𝔼 z : (Fin d → Res S.aux) × (Fin q → ModO K (D^a)), power B (S.signal s z) ≤ _
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ => Finset.expect_le Finset.univ_nonempty
    (fun y _ => power_scaled hB (S.factor_ge a) ?_)
  intro i σ
  rw [← add_assoc,mul_add _ _ B]
  exact add_le_add (S.cell_bound s (x,y) i σ) (le_mul_of_one_le_left hB (S.factor_ge a))

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A leaf estimate retaining enough slack for later extensions by digit representatives.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
structure Sound (x : Leaf K q) (B ε C : ℝ) : Prop where
  small (z : x.α) : Small (exp x.width * C) (x.sig z)
  power_le : 𝔼 z, power B (x.sig z) ≤ exp (x.width + sphereTerm K + ε)^2

lemma Sound.shaped [NeZero q] {x : Leaf K q} (h : Sound x B ε C) (hB : 0 ≤ B) :
    x.Shaped ε := by
  rw [Leaf.Shaped,div_le_iff₀' two_pos,log_le_iff_le_exp (by positivity),
    two_mul,exp_add,← pow_two,add_sub_assoc]
  refine le_trans ?_ h.power_le
  calc
    _ = 𝔼 z, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ (x.sig z i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib,Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

namespace Sites
variable (S : Sites K D) {d a : ℕ} [NeZero q]

lemma good (l : T.Loc) (s : Code S.aux D q (T.count d l)) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : q=2*d) (hd : 2^T.height ∣ d) (ha : 2^T.height ∣ a)
    (hs : s.Bounds (width T l S.aux) (cell K+B) ε C) :
    Sound (S.leaf s (T.count a l)) B ε (C+cell K) := by
  have ht : (0:ℝ) < D := by exact_mod_cast zero_lt_one.trans S.base.gt
  have he : (S.leaf s (T.count a l)).width =
      (T.count a l:ℝ) * log D + width T l S.aux := by
    rw [S.width_leaf l s hq hd ha,Readout.total_slots l ha,baseWidth,width]
    ring
  have hu : 0 ≤ width T l S.aux := by
    have h := T.share_pos l
    have hL : 0 ≤ log (Fintype.card (Res S.aux)) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    unfold width start
    positivity
  constructor
  · intro z i σ
    refine (S.cell_bound s z i σ).trans ?_
    rw [he,exp_add,exp_nat_mul,exp_log ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (hs.signal z.1 i σ) le_rfl).trans
        (le_mul_of_one_le_left (add_nonneg hC cell_pos) (one_le_exp_iff.mpr hu))) (by positivity)
  · refine (S.level_power s hB _).trans
      ((mul_le_mul_of_nonneg_left hs.power_le (sq_nonneg _)).trans_eq ?_)
    conv_rhs => rw [he,add_assoc _ _ (sphereTerm K),add_assoc _ _ ε,exp_add,exp_nat_mul,exp_log ht,mul_pow]

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A single environment for all input alphabets, parametrized by the leaf signals.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
variable {η : ℝ} {I : Sector} {ι : Type} {u : Ultrafilter ι} {L : Series u}

abbrev Labels (Y : T.Loc → Leaf K q) := ∀ l, (Y l).α
def paper (U : Fan η T I) (Y : T.Loc → Leaf K q) : Env (Labels Y) :=
  Env.pi fun l => Env.atom (U.tag l) (Y l).α

omit [NumberField K] in
lemma typed_leaf (U : Fan η T I) (Y : T.Loc → Leaf K q) (i : T.Loc) {α : Type}
    (f : (Y i).α → α) : (paper U Y).Typed (U.tag i) (fun x => f (x i)) :=
  fun _ _ e => congrArg f (e i le_rfl)

lemma leaf_log [NeZero q] (y : Leaf K q) :
    log (Nat.card y.α) = q * finrank ℚ K * y.width := by
  have he : 0 < finrank ℚ K := Module.finrank_pos
  have hq := NeZero.pos q
  rw [Leaf.width,Nat.card_eq_fintype_card,mul_div_cancel₀ _ (by positivity)]

lemma paper_heat (U : Fan η T I) (Y : T.Loc → Leaf K q) [NeZero q]
    {h : ℝ} (hh : 0 ≤ h) : (heat L (paper U Y) h).cost =
      Asymptotic.const u (h*I.mass*(q*finrank ℚ K*∑ l, (Y l).width)) := by
  unfold heat paper
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hh,leaf_log,U.tag_mass,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
An unbounded family of batch sizes with the same ordinary and auxiliary places and uniform shaping bounds.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
structure Batch (S : Sites K D) (T : Layout) (q : ℕ) where
  d : ℕ
  twice : q = 2*d
  div : 2^T.height ∣ d
  code (i : T.Loc) : Code S.aux D q (T.count d i)

namespace Batch
variable {S : Sites K D} (b : Batch S T q)

structure Good (B ε C : ℝ) : Prop where
  positive : 0 ≤ C
  bound (i : T.Loc) : (b.code i).Bounds (width T i S.aux) (cell K+B) ε C

def inputs (a : ℕ) (i : T.Loc) := S.leaf (b.code i) (T.count a i)
def N (a : ℕ) := S.lengths q b.d a

lemma exists_family (T : Layout) (hD : 1 < D) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ S : Sites K D, ∃ C : ℝ, ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m →
      ∃ b : Batch S T (m*k), b.Good B ε C := by
  obtain ⟨R⟩ := low_exists (K:=K) hD
  obtain ⟨v,hv,C,hC,k,hk,h⟩ := exists_codes (K:=K) T (zero_lt_one.trans hD)
    (add_nonneg (cell_pos (K:=K)) hB) hε
  obtain ⟨S,rfl,_⟩ := Sites.make R hv
  refine ⟨S,C,2^T.height * (2*k),by positivity,fun m hm => ?_⟩
  rw [← mul_assoc]
  have hd : 2^T.height ∣ m*2^T.height*k := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  choose s hs using h (m*2^T.height) (by positivity) hd
  exact ⟨⟨_,by rw [mul_left_comm],hd,s⟩,hC,hs⟩

variable [NeZero q] {a : ℕ}

lemma Good.sound (g : b.Good B ε C) (hB : 0 ≤ B) (ha : 2^T.height ∣ a) (i : T.Loc) :
    Sound (b.inputs a i) B ε (C+cell K) :=
  S.good i (b.code i) hB g.positive b.twice b.div ha (g.bound i)

lemma size (ha : 2^T.height ∣ a) (i : T.Loc) :
    (b.inputs a i).width = T.share i * S.baseWidth a :=
  S.width_leaf i (b.code i) b.twice b.div ha

open ProbeCalculus Cone in
lemma heat_eq {ι : Type} {u : Ultrafilter ι} {L : Series u} {η h : ℝ} {I : Sector}
    (U : Fan η T I) (ha : 2^T.height ∣ a) (hh : 0 ≤ h) :
    (heat L (paper U (b.inputs a)) h).cost =
      Asymptotic.const u (h*I.mass*Readout.volume S.union (b.N a)) := by
  rw [paper_heat U _ hh,N,S.total a b.twice]
  simp only [b.size ha,← Finset.sum_mul,T.sum_share,one_mul]

end Batch

end OrderTriple.Shaping
end
