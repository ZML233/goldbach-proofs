import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part18DivLaw
-- SPDX-License-Identifier: Apache-2.0

-- Primitive
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma sum_abs_bound {X : Type*} {S : Finset X} {f : X → ℝ} {R N : ℝ}
    (hr : 0 ≤ R) (hc : (S.card:ℝ) ≤ N) (hf : ∀ i ∈ S, |f i| ≤ R) :
    |∑ i ∈ S, f i| ≤ N*R := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hr

lemma sum_abs_support {X : Type*} {S T : Finset X} {f : X → ℝ} {R N : ℝ}
    (hr : 0 ≤ R) (hc : (T.card:ℝ) ≤ N) (hs : ∀ i ∈ S, f i ≠ 0 → i ∈ T)
    (hf : ∀ i ∈ S, |f i| ≤ R) :
    |∑ i ∈ S, f i| ≤ N*R := by
  let U := S.filter fun i => f i ≠ 0
  have he : ∑ i ∈ U, f i = ∑ i ∈ S, f i := sum_subset (filter_subset _ _)
    fun i hi hn => by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  rw [←he]
  have hsub : U ⊆ T := fun i hi => hs i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  exact sum_abs_bound hr ((Nat.cast_le.mpr (card_le_card hsub)).trans hc)
    (fun i hi => hf i (mem_filter.mp hi).1)

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n v : ℕ} (b : Batch r c n)
  {A B : K[X]}

def Y := (Fintype.card K:ℝ)^b.y
def separate (A : K[X]) := b.S.filter (IsCoprime A)
def primitive := ∑ A ∈ b.S, ∑ B ∈ b.separate A, b.cleanTotal A B
def crossCost (v : ℕ) := b.Y*normP b.g/normP b.D *
    (b.y*(b.volume*divCost 4 n/(Fintype.card K:ℝ)^v))
def sharedCost := b.y*(b.Y/(Fintype.card K:ℝ)^p.width (p.level n))*(b.volume*divCost 2 n)

lemma mem_separate : B ∈ b.separate A ↔ B ∈ b.S ∧ IsCoprime A B := mem_filter
lemma Y_pos : 0 < b.Y := by unfold Y;positivity

lemma distinct (ha : A ∈ b.S) (hb : B ∈ b.separate A) (hy : 0 < b.y) : B ≠ A := by
  rintro rfl
  have hu := (b.mem_separate.mp hb).2.isUnit_of_dvd dvd_rfl
  have he := (mem_monics.mp (b.mem_pick ha).1).1.eq_one_of_isUnit hu
  have hd := b.pick_degree ha
  rw [he,natDegree_one] at hd
  omega

lemma dirty_sum (ha : A ∈ b.S) (hd : b.D.natDegree ≤ b.y) (hpos : 0 < b.y)
    (hy : b.y*16 ≤ b.a+b.j) (hv : 2*v ≤ r.barrier (r.order n)) :
    |∑ B ∈ b.separate A, b.dirtyTotal A B| ≤ b.crossCost v := by
  have hvol := b.vol_pos
  have hc4 := divCost_pos 4 n
  refine sum_abs_support (by positivity) (b.step_pairs A hd) ?_ ?_
  · exact fun _ h hne => mem_filter.mpr ⟨(b.mem_separate.mp h).1,b.dirty_force hne⟩
  exact fun B h => b.cross_bound ha (b.mem_separate.mp h).1 (b.distinct ha h hpos) hy hv

lemma shared_sum (ha : A ∈ b.S) (hy : b.y*16 ≤ b.a+b.j) :
    |∑ B ∈ b.S.filter (fun B => ¬IsCoprime A B), b.allTotal A B| ≤ b.sharedCost := by
  refine sum_abs_bound (mul_nonneg b.vol_pos (divCost_pos ..)) (b.overlap ha) ?_
  exact fun _ h => b.all_le ha (mem_filter.mp h).1 (by omega)

lemma primitive_error (hd : b.D.natDegree ≤ b.y) (hpos : 0 < b.y)
    (hy : b.y*16 ≤ b.a+b.j) (hv : 2*v ≤ r.barrier (r.order n)) :
    |b.Q-b.primitive| ≤ b.Y*(b.crossCost v+b.sharedCost) := by
  have hR : 0 ≤ b.crossCost v + b.sharedCost := by
    have hv' := b.vol_pos
    have hh := b.Y_pos
    have h2 := divCost_pos 2 n
    have h4 := divCost_pos 4 n
    unfold crossCost sharedCost normP
    positivity
  change |(∑ A ∈ b.S, ∑ B ∈ b.S, b.allTotal A B) - b.primitive| ≤ _
  rw [primitive,←sum_sub_distrib]
  refine sum_abs_bound hR (by unfold Y;exact_mod_cast b.set_small) ?_
  intro A ha
  rw [←sum_filter_add_sum_filter_not _ (IsCoprime A),add_sub_right_comm,separate,←sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ (b.shared_sum ha hy))
  simp_rw [b.local_split,add_sub_cancel_left]
  exact b.dirty_sum ha hd hpos hy hv

end Batch
end
end ShiftFactor

-- PrimitiveCost
namespace ShiftFactor
open Polynomial Filter
noncomputable section

lemma primitive_money {X Y D G U y W V C2 C4 : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hd : 0 < D) (hg : 1 ≤ G) (hu : 0 < U) (hw : 0 < W) (hv : 0 < V)
    (h4 : 4*y*C4*U ≤ V) (h2 : 4*y*C2*U*D ≤ W) :
    Y*(Y*G/D*(y*(X/Y*C4/V))+y*(Y/W)*(X/Y*C2)) ≤ (X*D*Y*G/(D^2*U))/2 := by
  let Z := X*D*Y*G/(D^2*U)
  rw [mul_add]
  have h1 : Y*(Y*G/D*(y*(X/Y*C4/V))) ≤ Z/4 := by
    unfold Z
    field_simp
    linarith only [h4]
  have h3 : Y*(y*(Y/W)*(X/Y*C2)) ≤ Z/4 := by
    unfold Z
    have he := h2.trans (le_mul_of_one_le_right hw.le hg)
    field_simp
    linarith only [he]
  exact (add_le_add h1 h3).trans_eq (by unfold Z;ring)

lemma divCost_rate {N : ℝ} (hn : 2 ≤ N) {n k : ℕ} (hu : (n:ℝ)+1 ≤ N) (hk : k ≤ 4) :
    divCost k n ≤ N^30 := by
  have hle : 2*((n:ℝ)+1) ≤ N^2 := by rw [sq];gcongr
  unfold divCost
  refine (pow_le_pow_left₀ (by positivity) hle _).trans ?_
  rw [←pow_mul]
  have hh : 2^k ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) hk
  exact pow_le_pow_right₀ (by linarith) (by omega)

lemma primitive_rate {N y : ℝ} {n k : ℕ} (hn : 2 ≤ N) (hu : (n:ℝ)+1 ≤ N)
    (hy : 0 ≤ y) (hy' : y ≤ N) (hk : k ≤ 4) :
    4*y*divCost k n*N^16 ≤ N^64 := by
  have hcost := divCost_rate hn hu hk
  have hc := divCost_pos k n
  calc
    _ ≤ N^2*N*N^30*N^16 := by
      have h4 : 4 ≤ N^2 := by nlinarith
      gcongr
    _ = N^49 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

namespace Regime
variable {p : Plan} {q : ℕ} (r : Regime p q)

def guardDeg (u : ℕ) := 64*r.B*u

lemma guard_saves (u : ℕ) : 2*r.guardDeg u ≤ r.barrier u := by
  unfold guardDeg barrier
  rw [←mul_assoc,mul_comm u r.Z]
  exact Nat.mul_le_mul_right _ (by have := r.zlarge;omega)

lemma guard_width :
    ∀ᶠ n : ℕ in atTop, r.guardDeg (r.order n) + r.order n^2 ≤ p.width (p.level n) := by
  filter_upwards [r.outgrows_nat (64*r.B+1) 2,r.grows.eventually (eventually_ge_atTop 1)]
    with n hn hu
  rw [add_mul,one_mul] at hn
  exact le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left (64*r.B) (Nat.le_self_pow (by decide : 2≠0) (r.order n))) _) hn

end Regime
end
end ShiftFactor

-- BatchSize
namespace ShiftFactor
open Polynomial Filter
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

lemma Regime.order_le {q : ℕ} (r : Regime p q) (n : ℕ) : r.order n ≤ p.count (p.level n) := by
  exact_mod_cast (r.enough n).trans (mul_le_of_le_one_left (by positivity) p.hle)

namespace Batch

variable (b : Batch r c n)

lemma y_large (hu : 1 ≤ r.order n) : p.width (p.level n) ≤ b.y :=
  (Nat.le_mul_of_pos_left _ hu).trans b.degrees.1

lemma y_pos (hu : 1 ≤ r.order n) : 0 < b.y := (p.width_pos _).trans (b.y_large hu)

lemma small_y (r : Regime p (Fintype.card K)) (c : ℝ) {δ : ℝ} (hd : 0 < δ) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n, (C:ℝ)*b.y ≤ δ*n := by
  filter_upwards [p.eventual_fits (div_pos hd (by positivity : (0:ℝ)<(C:ℝ)+1))] with n hn b
  have ht := (b.degrees.2.trans (Nat.mul_le_mul_right _ (r.order_le n)))
  have h1 : p.count (p.level n) ≤ 2*(16*p.count (p.level n)*p.C)+1 := by
    have h := Nat.le_mul_of_pos_right (16*p.count (p.level n)) p.cpos
    omega
  have he : (b.y:ℝ) ≤ (2*(16*(p.count (p.level n):ℝ)*p.C)+1)*p.degree (p.level n) := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_right _ h1)
  refine le_trans (mul_le_mul_of_nonneg_left (he.trans hn) (Nat.cast_nonneg _)) ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma degree_room (r : Regime p (Fintype.card K)) (hc : 0 < c) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n, b.y*C ≤ b.a ∧ b.y*C ≤ b.j := by
  filter_upwards [small_y r c hc C,small_y r c (by norm_num : (0:ℝ)<1/2) C] with n ha hj b
  rw [mul_comm]
  have ht := (hj b).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (half_pos hc).le) (Nat.cast_nonneg _)).trans b.profile.longer)
  exact ⟨by exact_mod_cast (ha b).trans b.profile.admissible.1,by exact_mod_cast ht⟩

lemma size_power : (Fintype.card K:ℝ)^n = (Fintype.card K:ℝ)^(b.a+b.j)*normP b.D := by
  rw [normP,←pow_add,add_right_comm,b.profile.sizes]

omit [DecidableEq K] in
lemma norm_ge (F : K[X]) : 1 ≤ normP F :=
  one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=K))

lemma pow_quote {q : ℕ} (r : Regime p q) (u : ℕ) :
    (q:ℝ)^(4*r.loss u) = ((q:ℝ)^(r.B*u))^16 ∧
    (q:ℝ)^r.guardDeg u = ((q:ℝ)^(r.B*u))^64 := by
  rw [Regime.loss,Regime.guardDeg,←pow_mul,←pow_mul]
  constructor <;> congr 1 <;> ring

end Batch
end
end ShiftFactor

-- Prune
namespace ShiftFactor
open Polynomial Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

namespace Batch
variable (b : Batch r c n)

lemma primitive_rate_aux (hu : 1 ≤ r.order n) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 4) :
    4*(b.y:ℝ)*divCost k n*(Fintype.card K:ℝ)^(4*r.loss (r.order n)) ≤
      (Fintype.card K:ℝ)^r.guardDeg (r.order n) := by
  have h1 : (n:ℝ)+1 ≤ (Fintype.card K:ℝ)^(r.B*r.order n) := by exact_mod_cast r.small_n hu
  have h2 : (2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  rw [(pow_quote r _).1,(pow_quote r _).2]
  exact primitive_rate (h2.trans h1) h1 (Nat.cast_nonneg _)
    (le_trans (by exact_mod_cast b.limit.trans (Nat.le_succ n)) h1) hk

lemma discard_cost (hu : 1 ≤ r.order n) (hn : 1 ≤ n)
    (hw : r.guardDeg (r.order n)+r.order n^2 ≤ p.width (p.level n)) :
    b.Y*(b.crossCost (r.guardDeg (r.order n))+b.sharedCost) ≤ b.target/2 := by
  rw [target,b.size_power]
  unfold crossCost sharedCost volume Y
  have h1 := b.primitive_rate_aux hu hn 4 le_rfl
  have h2 := b.primitive_rate_aux hu hn 2 (by decide)
  refine primitive_money (by positivity) (by positivity) (by unfold normP; positivity)
    (norm_ge _) (by positivity) (by positivity) (by positivity) h1 ?_
  refine (mul_le_mul_of_nonneg_right h2 (by unfold normP;positivity : 0 ≤ normP b.D)).trans ?_
  rw [normP,←pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K))
    ((Nat.add_le_add_left b.profile.small _).trans hw)

theorem prune (r : Regime p (Fintype.card K)) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n, |b.Q-b.primitive| ≤ b.target/2 := by
  filter_upwards [r.guard_width,r.grows.eventually (eventually_ge_atTop 1),
    degree_room r hc 16,eventually_ge_atTop 1] with n hw hu hj hn b
  have hd : b.D.natDegree ≤ b.y := b.profile.small.trans
    ((Nat.le_add_left _ _).trans (hw.trans (b.y_large hu)))
  exact (b.primitive_error hd (b.y_pos hu) ((hj b).1.trans (Nat.le_add_right _ _))
    (r.guard_saves _)).trans (b.discard_cost hu hn hw)

end Batch

def PrimitiveGoal :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (r : Regime p (Fintype.card K)) (c : ℝ),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 →
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n, b.primitive ≤ b.target/2

theorem energy_of_primitive (h : PrimitiveGoal) : EnergyGoal := by
  intro p K _ _ _ r c hk hc hc'
  filter_upwards [h p K r c hk hc hc',Batch.prune r hc] with n hn ht b
  linarith only [hn b,(le_abs_self _).trans (ht b)]

theorem pair_of_primitive (h : PrimitiveGoal) : MainGoal ∧ SplitGoal :=
  pair_of_energy (energy_of_primitive h)

end
end ShiftFactor

-- Equation
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

def tie (H D A B : K[X]) (x z : Point K) (t : K[X]) :=
  B*input D x-A*input D z=H*t

def valid (A B : K[X]) (x z : Point K) :=
  cleanPair x z ∧ IsCoprime A x.2 ∧ IsCoprime B z.2

lemma tie.unique {H D A B : K[X]} {x z : Point K} {t v : K[X]} (h : H ≠ 0)
    (ht : tie H D A B x z t) (hv : tie H D A B x z v) : t=v :=
  mul_left_cancel₀ h (ht.symm.trans hv)

namespace Batch
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Batch r c n) {A B L : K[X]} {x z : Point K}

lemma tie_eq (ha : A ∈ b.S) (hb : B ∈ b.separate A) :
    tie b.H b.D A B x z (B-A) ↔
      A ∣ output b.s b.h b.D x ∧ B ∣ output b.s b.h b.D z ∧
        output b.s b.h b.D x/A = output b.s b.h b.D z/B := by
  have hB := b.mem_separate.mp hb
  have ht := ExtractAux.determinant_equiv b.s b.H A B (b.D*x.1) x.2 (b.D*z.1) z.2
    b.sign_ne (b.pick_ne ha) (b.pick_ne hB.1) hB.2
  unfold H at ht
  rw [affine b.sign_ne,affine b.sign_ne,mul_assoc B,mul_assoc A] at ht
  exact ht.symm

lemma tie_cofactor (ha : A ∈ b.S) (hb : B ∈ b.separate A)
    (hx : x ∈ b.X) (ht : tie b.H b.D A B x z (B-A)) :
    ∃ L ∈ b.T, A*L=output b.s b.h b.D x ∧ B*L=output b.s b.h b.D z := by
  obtain ⟨hu,hv,he⟩ := (b.tie_eq ha hb).mp ht
  obtain ⟨hm,hc⟩ := b.mem_pick ha
  have hg := hc.symm.of_isCoprime_of_dvd_left b.common.right
  have hd := b.common.divide b.sign_ne x.1 x.2
  refine ⟨_,mem_cofactors (b.output_mem _ hx) hm hd hg hu,
    EuclideanDomain.mul_div_cancel' (b.pick_ne ha) hu,?_⟩
  rw [he]
  exact EuclideanDomain.mul_div_cancel' (b.pick_ne (b.mem_separate.mp hb).1) hv

lemma unit_right (ha : A ∈ b.S) (hd : A ∣ output b.s b.h b.D x) : IsCoprime A x.2 := by
  have hh := (affine_dvd b.sign_ne).mp hd
  rw [mul_comm (b.D*x.1)] at hh
  exact coprime_of_shift (b.mem_pick ha).2 hh

lemma valid_iff (ha : A ∈ b.S) (hb : B ∈ b.separate A)
    (ht : tie b.H b.D A B x z (B-A)) :
    valid A B x z ↔ cleanPair x z := by
  obtain ⟨hu,hv,_⟩ := (b.tie_eq ha hb).mp ht
  exact ⟨And.left,fun hh => ⟨hh,b.unit_right ha hu,b.unit_right (b.mem_separate.mp hb).1 hv⟩⟩

lemma gap_mem (ha : A ∈ b.S) (hb : B ∈ b.S) : B-A ∈ ball K b.y :=
  mem_ball.mpr (degree_between (b.mem_pick hb).1 (b.mem_pick ha).1)

lemma sum_equation (ha : A ∈ b.S) (hb : B ∈ b.separate A) (hx : x ∈ b.X) (hz : z ∈ b.X) :
    (∑ L ∈ b.T, if A*L=output b.s b.h b.D x ∧ B*L=output b.s b.h b.D z ∧ cleanPair x z then
      b.pairFee x z else 0) =
    if valid A B x z ∧ tie b.H b.D A B x z (B-A) then b.pairFee x z else 0 := by
  split
  · rename_i hh
    obtain ⟨L,hL,hA,hB⟩ := b.tie_cofactor ha hb hx hh.2
    rw [sum_eq_single_of_mem L hL,ite_eq_left ⟨hA,hB,hh.1.1⟩]
    exact fun L' _ hn => ite_eq_right fun h =>
      hn (mul_left_cancel₀ (b.pick_ne ha) (h.1.trans hA.symm))
  rename_i hh
  exact sum_eq_zero fun L _ => ite_eq_right fun ⟨hA,hB,hc⟩ => by
    have ht := b.cross_eq (b.mem_layer.mpr ⟨hx,hA⟩) (b.mem_layer.mpr ⟨hz,hB⟩)
    exact hh ⟨(b.valid_iff ha hb ht).mpr hc,ht⟩

end Batch
end
end ShiftFactor

-- Arc
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]

def minor (W : K[X] → ℝ) (t : K[X]) := (if t = 0 then (1:ℝ) else 0) - W t

def weigh (R : Prop) (v : ℝ) := if R then v else 0

lemma weigh_add (R : Prop) (v w : ℝ) : weigh R (v+w) = weigh R v + weigh R w := by
  unfold weigh
  split <;> simp

namespace Batch
variable [Fintype K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Batch r c n) {A B : K[X]} {x z : Point K}

def edge (A B : K[X]) (x z : Point K) (t : K[X]) :=
  valid A B x z ∧ tie b.H b.D A B x z t

def along (W : K[X] → ℝ) (A B : K[X]) (x z : Point K) :=
  ∑ t ∈ ball K b.y, weigh (b.edge A B x z t) (b.pairFee x z * W (t-(B-A)))

def arcs (W : K[X] → ℝ) :=
  ∑ A ∈ b.S, ∑ B ∈ b.separate A, ∑ x ∈ b.X, ∑ z ∈ b.X, b.along W A B x z

lemma along_sum (ha : A ∈ b.S) (hb : B ∈ b.separate A) (W : K[X] → ℝ) (x z : Point K) :
    b.along W A B x z + b.along (minor W) A B x z =
      if valid A B x z ∧ tie b.H b.D A B x z (B-A) then b.pairFee x z else 0 := by
  rw [along,along,←sum_add_distrib,sum_eq_single_of_mem (B-A)
    (b.gap_mem ha (b.mem_separate.mp hb).1)]
  · unfold weigh edge minor
    split <;> simp;ring
  intro t _ ht
  rw [←weigh_add,←mul_add,minor,ite_eq_right (sub_ne_zero.mpr ht)]
  simp [weigh]

lemma clean_eq (ha : A ∈ b.S) (hb : B ∈ b.separate A) :
    b.cleanTotal A B =
      ∑ x ∈ b.X, ∑ z ∈ b.X,
        if valid A B x z ∧ tie b.H b.D A B x z (B-A) then b.pairFee x z else 0 := by
  let f (L : K[X]) (x z : Point K) :=
    if A*L=output b.s b.h b.D x ∧ B*L=output b.s b.h b.D z ∧ cleanPair x z then b.pairFee x z else 0
  have he (L) : b.localSum A B L cleanPair = ∑ x ∈ b.X, ∑ z ∈ b.X, f L x z := by
    unfold localSum layer f
    simp only [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split <;> rename_i ht
    · exact sum_congr rfl fun z _ => by split_ifs <;> simp_all
    simp [ht]
  unfold cleanTotal
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z hz => b.sum_equation ha hb hx hz

theorem arc_split (W : K[X] → ℝ) : b.primitive = b.arcs W + b.arcs (minor W) := by
  unfold primitive arcs
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  rw [b.clean_eq ha hb]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => (b.along_sum ha hb W x z).symm

end Batch
end
end ShiftFactor
