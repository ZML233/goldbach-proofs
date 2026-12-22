import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part05PacketPrimes
-- SPDX-License-Identifier: Apache-2.0

-- PacketSlice
-- CrossBound
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {side : Bool}


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n v : ℕ} (b : Packet side r c n)
  {A B L P : K[X]}

lemma vol_pos : 0 ≤ b.volume := by unfold volume;positivity

lemma cross_cost (ha : A ∈ b.S) (hb : B ∈ b.S) (hy : b.y*16 ≤ b.a+b.j)
    (hp : P ≠ 0) (hd : P.natDegree ≤ b.y) (hv : 2*v ≤ P.natDegree) :
    ∑ L ∈ (b.live A).filter (fun L => P ∣ b.decode A L), b.mult A L*b.mult B L ≤
      b.volume * divCost 4 n / (Fintype.card K:ℝ)^v := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hs : (b.live A).filter (fun L => P ∣ b.decode A L) ⊆ b.T :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine sum_four hs ?_ (b.mult_moment ha (by decide : (4:ℕ) ≠ 0) hy)
    (b.mult_moment hb (by decide) hy)
  have hc := b.rare_progression ha hp (by omega)
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have hle : ((Fintype.card K:ℝ)^v)^2 ≤ normP P := by
    rw [←pow_mul,mul_comm v,normP]
    exact pow_le_pow_right₀ hq hv
  rw [le_div_iff₀ (by unfold normP;positivity),mul_comm] at hc
  exact ((mul_le_mul_of_nonneg_right hle (by positivity)).trans hc).trans
    (le_mul_of_one_le_right b.vol_pos (divCost_large ..))

lemma cross_bound (ha : A ∈ b.S) (hb : B ∈ b.S) (hne : B ≠ A)
    (hy : b.y*16 ≤ b.a+b.j) (hv : 2*v ≤ r.barrier (r.order n)) :
    |b.dirtyTotal A B| ≤ b.y*(b.volume * divCost 4 n / (Fintype.card K:ℝ)^v) := by
  let I := largeFactors (B-A) (r.barrier (r.order n))
  let S (P : K[X]) := (b.live A).filter (fun L => P ∣ b.decode A L)
  have hh := sub_ne_zero.mpr hne
  have hh' := b.diff_le ha hb
  have hI : (I.card:ℝ) ≤ b.y := by exact_mod_cast ((largeFactors_le hh _).trans hh')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hI (by
    have := b.vol_pos;have := divCost_pos 4 n;positivity))
  refine sum_union_bound S (g:=fun L => b.mult A L*b.mult B L)
    (fun _ => mul_nonneg (b.mult_pos ..) (b.mult_pos ..)) (fun L _ => b.localSum_le ..) ?_ ?_
  · intro L hL hn
    obtain ⟨x,hx,z,hz,he,h1,h2⟩ := b.localSum_ne (R:=fun x z => ¬cleanPair x z) hn
    obtain ⟨P,hp,hd,hl,hd'⟩ := b.obstruction_dvd hx hz h1 h2 he
    exact ⟨P,(mem_large hh).mpr ⟨hp,hd,hl.le⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hL,⟨x,hx⟩⟩,hd'⟩⟩
  intro P hP
  obtain ⟨hp,hd,hl⟩ := (mem_large hh).mp hP
  exact b.cross_cost ha hb hy hp.2.ne_zero ((natDegree_le_of_dvd hd hh).trans hh') (hv.trans hl)

end Packet
end
end ShiftFactor

-- Primitive
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n v : ℕ} (b : Packet side r c n)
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

end Packet
end
end ShiftFactor

-- BatchSize
namespace ShiftFactor
open Polynomial Filter
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
namespace Packet

variable (b : Packet side r c n)

lemma y_large (hu : 1 ≤ r.order n) : p.width (p.level n) ≤ b.y :=
  (Nat.le_mul_of_pos_left _ hu).trans b.degrees.1

lemma y_pos (hu : 1 ≤ r.order n) : 0 < b.y := (p.width_pos _).trans (b.y_large hu)

lemma small_y (r : Regime p (Fintype.card K)) (c : ℝ) {δ : ℝ} (hd : 0 < δ) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Packet side r c n, (C:ℝ)*b.y ≤ δ*n := by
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
    ∀ᶠ n : ℕ in atTop, ∀ b : Packet side r c n, b.y*C ≤ b.a ∧ b.y*C ≤ b.j := by
  filter_upwards [small_y r (side:=side) c hc C] with n ha b
  rw [mul_comm]
  exact ⟨by exact_mod_cast (ha b).trans b.profile.minA,by exact_mod_cast (ha b).trans b.profile.minJ⟩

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

end Packet
end
end ShiftFactor

-- Prune
namespace ShiftFactor
open Polynomial Filter
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
namespace Packet
variable (b : Packet side r c n)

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
    ∀ᶠ n : ℕ in atTop, ∀ b : Packet side r c n, |b.Q-b.primitive| ≤ b.target/2 := by
  filter_upwards [r.guard_width,r.grows.eventually (eventually_ge_atTop 1),
    degree_room (side:=side) r hc 16,eventually_ge_atTop 1] with n hw hu hj hn b
  have hd : b.D.natDegree ≤ b.y := b.profile.small.trans
    ((Nat.le_add_left _ _).trans (hw.trans (b.y_large hu)))
  exact (b.primitive_error hd (b.y_pos hu) ((hj b).1.trans (Nat.le_add_right _ _))
    (r.guard_saves _)).trans (b.discard_cost hu hn hw)

end Packet
end
end ShiftFactor

-- Equation
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K]
namespace Packet
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Packet side r c n) {A B L : K[X]} {x z : Point K}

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

end Packet
end
end ShiftFactor

-- Arc
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [DecidableEq K]
namespace Packet
variable [Fintype K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Packet side r c n) {A B : K[X]} {x z : Point K}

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

end Packet
end
end ShiftFactor

-- ArcGoal
namespace ShiftFactor
open Filter Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
namespace Packet

variable (b : Packet side r c n)

def phase := major K b.y (r.span n)
def budget := (Fintype.card K:ℝ)^(n+b.y)/(Fintype.card K:ℝ)^(5*r.quad n)

lemma target_room (hu : 16*r.B+2 ≤ r.order n) : b.budget ≤ b.target/4 := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q;exact_mod_cast r.qlarge
  have he : b.D.natDegree*2+4*r.loss (r.order n)+2 ≤ 5*r.quad n := by
    have ht := Nat.mul_le_mul_right (r.order n) hu
    have hv := b.profile.small
    rw [add_mul,←sq] at ht
    rw [Regime.quad,Regime.loss,mul_assoc 4 r.B,←mul_assoc 4 4,←mul_assoc,show (4:ℕ)*4=16 from rfl]
    omega
  have h1 : normP b.D^2 * q^(4*r.loss (r.order n))*4 ≤ q^(5*r.quad n) := by
    have h4 : 4 ≤ q^2 := by nlinarith
    unfold normP
    change (q^b.D.natDegree)^2*_ * _ ≤ _
    rw [←pow_mul,←pow_add]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      ((pow_add q _ _).symm.le.trans (pow_le_pow_right₀ (by linarith) he))
  rw [budget,target,div_div,←pow_add]
  exact div_le_div₀ (by unfold normP;positivity) (le_mul_of_one_le_right (by positivity) (norm_ge _))
    (by unfold normP;positivity) h1

end Packet
end
end ShiftFactor

-- Measures
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section
variable {side : Bool}


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet side r c n)

lemma major_size (hs : Stage r n) :
    ((majors K b.y (r.span n)).card:ℝ) ≤ r.factor n^61 := by
  have ht : r.span n ≤ b.y := by
    have := hs.room.trans (b.y_large hs.one)
    unfold Regime.span;omega
  have hh : (r.span n:ℝ)+1 ≤ r.factor n :=
    (by exact_mod_cast Nat.succ_le_succ (ht.trans b.limit) :
      (r.span n:ℝ)+1 ≤ (n:ℝ)+1).trans hs.n_size
  have := hs.factor_pos
  refine (Nat.cast_le.mpr (majors_count K b.y (r.span n) ht)).trans ?_
  push_cast
  rw [show 3*r.span n=60*r.quad n by unfold Regime.span;omega,r.factor_pow,pow_succ' (r.factor n) 60]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end Packet
end
end ShiftFactor
