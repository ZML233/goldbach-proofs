import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part42Initial
-- SPDX-License-Identifier: Apache-2.0

-- Blockers
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def factors (T : Palette K) (F : K[X]) := univ.filter fun p : T.P => T.val p ∣ F

@[simp] lemma mem_factors {F : K[X]} : p ∈ T.factors F ↔ T.val p ∣ F := by simp [factors]

lemma factors_card (T : Palette K) {F : K[X]} (hf : F ≠ 0) :
    (T.factors F).card ≤ F.natDegree := by
  have hd : T.value (T.factors F) ∣ F := value_dvd.mpr fun _ hp => mem_factors.mp hp
  refine le_trans (b:=T.deg (T.factors F)) ?_ (natDegree_le_of_dvd hd hf)
  rw [T.deg_eq]
  simpa using (sum_le_sum (s:=T.factors F) fun p _ =>
    (show 1 ≤ (T.val p).natDegree from (T.prime p).2.natDegree_pos))

lemma clear_iff {F : K[X]} : Disjoint D (T.factors F) ↔ IsCoprime (T.value D) F := by
  constructor
  · intro h
    exact IsCoprime.prod_left fun p hp => (T.prime p).2.coprime_iff_not_dvd.mpr
      (fun hd => disjoint_left.mp h hp (mem_factors.mpr hd))
  intro h
  exact disjoint_left.mpr fun p hp hq => (T.prime p).2.not_isUnit
    (h.isUnit_of_dvd' (dvd_value.mpr hp) (mem_factors.mp hq))

variable [DecidableEq K]

def blockers (T : Palette K) (x : T.Node) := x.2 ∪ T.factors x.1.2

def forbid (T : Palette K) (z : T.Node × T.Node) := T.blockers z.1 ∪ T.blockers z.2

lemma clear {x : T.Node} : Disjoint D (T.blockers x) ↔
    Disjoint D x.2 ∧ IsCoprime (T.value D) x.1.2 := by
  rw [blockers,disjoint_union_right,clear_iff]

def adjoin (T : Palette K) (D : Finset T.P) (x : T.Node) : T.Node := (x.1,D ∪ x.2)
def removeFrom (T : Palette K) (D : Finset T.P) (x : T.Node) : T.Node := (x.1,x.2 \ D)

lemma remove_adjoin {x : T.Node} (hd : Disjoint D x.2) :
    T.removeFrom D (T.adjoin D x)=x := by
  simp only [removeFrom,adjoin,union_sdiff_left,sdiff_eq_self_of_disjoint hd.symm,Prod.mk.eta]

lemma adjoin_remove {x : T.Node} (h : D ⊆ x.2) :
    T.adjoin D (T.removeFrom D x)=x :=
  Prod.ext rfl (union_sdiff_of_subset h)

end
end ShiftFactor.Palette

-- Allowance
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

variable [DecidableEq K]

def supplyFor (T : Palette K) (k : ℕ) (E : Finset T.P) :=
  ∑ D ∈ T.tower k with Disjoint D E, T.fuel D

def costsFor (T : Palette K) (k : ℕ) (E : Finset T.P) :=
  ∑ D ∈ T.tower k with ¬Disjoint D E, T.fuel D

lemma split_supply (T : Palette K) (k : ℕ) (E : Finset T.P) :
    T.supplyFor k E+T.costsFor k E=T.reserve k :=
  sum_filter_add_sum_filter_not _ _ _

lemma supplyFor_nonneg (T : Palette K) (k : ℕ) (E : Finset T.P) : 0 ≤ T.supplyFor k E :=
  sum_nonneg fun _ _ => (T.fuel_pos _).le

lemma costsFor_nonneg (T : Palette K) (k : ℕ) (E : Finset T.P) : 0 ≤ T.costsFor k E :=
  sum_nonneg fun _ _ => (T.fuel_pos _).le

omit [DecidableEq K] in
lemma loss_mul {Z : ℝ} (hz : 2 ≤ Z) (he : (E.card:ℝ) ≤ Z^3)
    (hm : (T.mult k:ℝ) ≤ Z^201) (hc : T.cost*Z^1999 ≤ 1) :
    (Z^100+1)*(2*T.mult k*((E.card:ℝ)*T.cost)) ≤ 1 := by
  have hp : 1≤Z := (by norm_num : (1:ℝ) ≤ 2).trans hz
  have hi : 0 < Z := zero_lt_one.trans_le hp
  have ht := T.cost_pos
  have h1 : Z^100+1 ≤ Z^101 := by
    rw [pow_succ' Z 100]
    exact (add_le_add_right (one_le_pow₀ hp) _).trans
      ((two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hz (by positivity)))
  rw [←mul_assoc,←mul_assoc,mul_comm _ T.cost]
  refine le_trans ?_ hc
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  calc
    _ ≤ Z^101*(Z*Z^201)*Z^3 := by gcongr
    _ ≤ _ := by
      rw [←pow_succ',←pow_add,←pow_add]
      exact pow_le_pow_right₀ hp (by decide)

lemma rare_bound {Z : ℝ} (hz : 2 ≤ Z) (he : (E.card:ℝ) ≤ Z^3)
    (ham : T.ample k) (hk : 0<k)
    (hm : (T.mult k:ℝ) ≤ Z^201) (hc : T.cost*Z^1999 ≤ 1) :
    T.costsFor k E*Z^100 ≤ T.supplyFor k E := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hu : (T.mult k:ℝ) ≤ Z^201 :=
    le_trans (by unfold mult;gcongr;omega : (T.mult k:ℝ) ≤ T.mult (k+1)) hm
  have ht := avoid_cost E (ham.sub (Nat.le_succ _))
  have hg : (Z^100+1)*T.costsFor (k+1) E ≤ T.reserve (k+1) := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Z^100+1)).trans ?_
    rw [mul_right_comm (2*(T.mult k:ℝ)) (T.reserve _),←mul_assoc]
    exact mul_le_of_le_one_left ham.pos.le (loss_mul hz he hu hc)
  rw [←T.split_supply _ E,add_mul,one_mul,mul_comm] at hg
  exact le_of_add_le_add_right hg

end
end ShiftFactor.Palette

-- Enlarge
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

def cohort (hs : Stage r n) (d : ℕ) := b.rowsFor (b.arena hs d).lists

lemma mem_cohort : x ∈ b.cohort hs d ↔
    x.1 ∈ b.X ∧ (b.arena hs d).outer x.2 ∧ b.useRow x := by
  rw [cohort,b.mem_rowsFor,Arena.mem_lists]

lemma pick_row : x.2 ∈ b.collections ↔ (b.arena hs d).picked x.2 :=
  Palette.mem_collections

lemma emb_adjoin (he : Disjoint D x.2) :
    (b.emb (b.palette.adjoin D x)).1.1=b.palette.value D*(b.emb x).1.1 := by
  simp only [emb,Palette.adjoin,Palette.value_join he,mul_assoc]

lemma use_adjoin (he : Disjoint D x.2) :
    b.useRow (b.palette.adjoin D x) ↔ IsCoprime (b.palette.value D) x.1.2 ∧ b.useRow x := by
  rw [useRow,indiv,b.emb_adjoin he,IsCoprime.mul_left_iff]
  rfl

lemma bigger (hm : (b.arena hs d).middle D) (hx : x ∈ b.rowsFor b.collections)
    (he : Disjoint D (b.palette.blockers x)) :
    b.palette.adjoin D x ∈ b.cohort hs d := by
  obtain ⟨h1,h2,h3⟩ := b.mem_rowsFor.mp hx
  obtain ⟨h4,h5⟩ := Palette.clear.mp he
  refine b.mem_cohort.mpr ⟨h1,?_,(b.use_adjoin h4).mpr ⟨h5,h3⟩⟩
  exact (Arena.route_insert hm (b.pick_row.mp h2) h4.symm).1

lemma smaller (hx : x ∈ b.cohort hs d) (hd : D ∈ (b.arena hs d).routes x.2) :
    b.palette.removeFrom D x ∈ b.rowsFor b.collections ∧
    Disjoint D (b.palette.blockers (b.palette.removeFrom D x)) := by
  obtain ⟨h1,h2,h3⟩ := b.mem_cohort.mp hx
  have he : Disjoint D (b.palette.removeFrom D x).2 := sdiff_disjoint.symm
  have ha := b.use_adjoin he
  rw [Palette.adjoin_remove (Arena.route_sub hd)] at ha
  obtain ⟨hp,hu⟩ := ha.mp h3
  exact ⟨b.mem_rowsFor.mpr ⟨h1,Palette.mem_collections.mpr (Arena.route_picked h2 hd),hu⟩,
    Palette.clear.mpr ⟨he,hp⟩⟩

lemma area_adjoin (he : Disjoint D x.2) (hf : Disjoint D y.2) :
    area (b.emb (b.palette.adjoin D x)).1 (b.emb (b.palette.adjoin D y)).1=
    b.palette.value D*area (b.emb x).1 (b.emb y).1 := by
  rw [area,b.emb_adjoin he,b.emb_adjoin hf,area]
  simp only [emb,Palette.adjoin]
  ring

end
end ShiftFactor.Batch

-- AddPairs
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

abbrev Augment := Finset b.palette.P × b.PairIndex

def additions (hs : Stage r n) (d : ℕ) :=
  ((b.arena hs d).mids ×ˢ b.starts).filter fun z => Disjoint z.1 (b.palette.forbid z.2)

def resultPairs (hs : Stage r n) (d : ℕ) :=
  ((b.cohort hs d) ×ˢ (b.cohort hs d)).filter fun z => (b.arena hs d).middle (z.1.2 ∩ z.2.2)

def expandPair (z : b.Augment) : b.PairIndex :=
  (b.palette.adjoin z.1 z.2.1,b.palette.adjoin z.1 z.2.2)

def shrinkPair (z : b.PairIndex) : b.Augment :=
  let D := z.1.2 ∩ z.2.2
  (D,b.palette.removeFrom D z.1,b.palette.removeFrom D z.2)

lemma mem_additions : (D,x,y) ∈ b.additions hs d ↔
    (b.arena hs d).middle D ∧ x ∈ b.rowsFor b.collections ∧ y ∈ b.rowsFor b.collections ∧
    Disjoint x.2 y.2 ∧ Disjoint D (b.palette.blockers x) ∧ Disjoint D (b.palette.blockers y) := by
  simp only [additions,mem_filter,mem_product,Arena.mem_mids,b.mem_starts,Palette.forbid,
    disjoint_union_right,and_assoc]

lemma mem_result : (x,y) ∈ b.resultPairs hs d ↔ x ∈ b.cohort hs d ∧ y ∈ b.cohort hs d ∧
    (b.arena hs d).middle (x.2 ∩ y.2) := by
  simp only [resultPairs,mem_filter,mem_product,and_assoc]

lemma common_adjoin (h : Disjoint x.2 y.2) (D : Finset b.palette.P) :
    (b.palette.adjoin D x).2 ∩ (b.palette.adjoin D y).2=D := by
  change (D ∪ x.2) ∩ (D ∪ y.2)=D
  rw [←union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp h,union_empty]

lemma expand_mem {z : b.Augment} (hz : z ∈ b.additions hs d) :
    b.expandPair z ∈ b.resultPairs hs d := by
  obtain ⟨D,x,y⟩ := z
  obtain ⟨hm,hx,hy,h,h1,h2⟩ := b.mem_additions.mp hz
  exact b.mem_result.mpr ⟨b.bigger hm hx h1,b.bigger hm hy h2,by rw [b.common_adjoin h];exact hm⟩

lemma shrink_expand {z : b.Augment} (hz : z ∈ b.additions hs d) :
    b.shrinkPair (b.expandPair z)=z := by
  obtain ⟨D,x,y⟩ := z
  obtain ⟨_,_,_,h,h1,h2⟩ := b.mem_additions.mp hz
  simp only [shrinkPair,expandPair,b.common_adjoin h,
    Palette.remove_adjoin (Palette.clear.mp h1).1,Palette.remove_adjoin (Palette.clear.mp h2).1]

end
end ShiftFactor.Batch
