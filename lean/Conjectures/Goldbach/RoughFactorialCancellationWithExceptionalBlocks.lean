import Mathlib

/- A marked block gives a partition of the complement. We use the same
bijection first to evaluate the unweighted sum, then to peel off one
exceptional block at a time. -/

namespace BlockTransform
open Finset

abbrev A := Finset ℕ
abbrev Family := Finset A
def P (V : A) : Finset Family :=
  V.powerset.powerset.filter fun π =>
    ∅ ∉ π ∧ ∀ i ∈ V, (π.filter fun B => i ∈ B).card = 1
def blocks (V : A) := V.powerset.erase ∅

variable {V B E : A} {π : Family}

lemma memP : π ∈ P V ↔ (∀ B ∈ π, B ⊆ V ∧ B.Nonempty) ∧
    (∀ i ∈ V, ∃ B ∈ π, i ∈ B) ∧
    (∀ B ∈ π, ∀ E ∈ π, B ≠ E → Disjoint B E) := by
  simp only [P,mem_filter,mem_powerset]
  constructor
  · rintro ⟨s,n,p⟩
    refine ⟨fun B h => ⟨mem_powerset.mp (s h),nonempty_iff_ne_empty.mpr (by
      rintro rfl; exact n h)⟩,?_,?_⟩
    · intro i hi
      obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (π.filter fun B => i ∈ B).card by rw [p i hi]; decide)
      exact ⟨B,mem_filter.mp hB⟩
    · intro B b E e ne
      apply disjoint_left.mpr
      intro i u v
      exact ne (card_le_one.mp (p i ((mem_powerset.mp (s b)) u)).le
        B (mem_filter.mpr ⟨b,u⟩) E (mem_filter.mpr ⟨e,v⟩))
  · rintro ⟨s,p,d⟩
    refine ⟨fun B b => mem_powerset.mpr (s B b).1,fun h => (s _ h).2.ne_empty rfl,?_⟩
    intro i hi
    obtain ⟨B,b,u⟩ := p i hi
    apply card_eq_one.mpr
    refine ⟨B,?_⟩
    ext E
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨e,v⟩
      exact by_contra fun ne => disjoint_left.mp (d _ e _ b ne) v u
    · rintro rfl
      exact ⟨b,u⟩

lemma memB : B ∈ blocks V ↔ B ⊆ V ∧ B.Nonempty := by
  simp only [blocks,mem_erase,mem_powerset,nonempty_iff_ne_empty,and_comm]

lemma inc (p : π ∈ P V) (b : B ∈ π) : B ∈ blocks V :=
  memB.mpr ((memP.mp p).1 B b)

lemma remove (p : π ∈ P V) (b : B ∈ π) : π.erase B ∈ P (V \ B) := by
  obtain ⟨s,c,d⟩ := memP.mp p
  refine memP.mpr ⟨?_,?_,fun U u T t => d U (mem_of_mem_erase u) T (mem_of_mem_erase t)⟩
  · intro E e
    obtain ⟨ne,h⟩ := mem_erase.mp e
    exact ⟨fun i hi => mem_sdiff.mpr ⟨(s E h).1 hi,disjoint_left.mp (d E h B b ne) hi⟩,(s E h).2⟩
  · intro i hi
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    obtain ⟨E,e,r⟩ := c i h
    exact ⟨E,mem_erase.mpr ⟨by rintro rfl; exact n r,e⟩,r⟩

lemma apart (p : π ∈ P (V \ B)) (e : E ∈ π) : Disjoint B E :=
  disjoint_right.mpr fun _ h => (mem_sdiff.mp (((memP.mp p).1 E e).1 h)).2

lemma fresh (b : B ∈ blocks V) (p : π ∈ P (V \ B)) : B ∉ π := by
  intro h
  obtain ⟨x,hx⟩ := (memB.mp b).2
  exact disjoint_left.mp (apart p h) hx hx

lemma extend (b : B ∈ blocks V) (p : π ∈ P (V \ B)) : insert B π ∈ P V := by
  obtain ⟨s,c,d⟩ := memP.mp p
  refine memP.mpr ⟨?_,?_,?_⟩
  · intro E e
    rcases mem_insert.mp e with rfl|h
    · exact memB.mp b
    exact ⟨(s _ h).1.trans sdiff_subset,(s _ h).2⟩
  · intro i h
    by_cases u : i ∈ B
    · exact ⟨B,mem_insert_self ..,u⟩
    obtain ⟨T,t,v⟩ := c i (mem_sdiff.mpr ⟨h,u⟩)
    exact ⟨T,mem_insert_of_mem t,v⟩
  · intro E e T t ne
    rcases mem_insert.mp e with rfl|u <;> rcases mem_insert.mp t with rfl|v
    · exact (ne rfl).elim
    · exact apart p v
    · exact (apart p u).symm
    · exact d E u T v ne

lemma size (p : π ∈ P V) : π.card ≤ V.card := by
  obtain ⟨s,_,d⟩ := memP.mp p
  have q : (↑π : Set A).PairwiseDisjoint id := fun _ a _ b e => d _ a _ b e
  calc
    _ = ∑ _ ∈ π, 1 := by simp
    _ ≤ ∑ B ∈ π, B.card := sum_le_sum fun B h => card_pos.mpr (s _ h).2
    _ = (π.biUnion id).card := (card_biUnion q).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun B h => (s B h).1)
end BlockTransform

namespace BlockTransform
open Finset
variable {V B E : A} {π : Family} {d r : ℕ}

lemma marked (V : A) (f : Family → A → ℝ) :
    ∑ π ∈ P V, ∑ B ∈ π, f π B =
    ∑ B ∈ blocks V, ∑ ρ ∈ P (V \ B), f (insert B ρ) B := by
  calc
    _ = ∑ π ∈ P V, ∑ B ∈ blocks V, if B ∈ π then f π B else 0 := by
      refine sum_congr rfl fun π p => ?_
      rw [← sum_filter]
      have h : (blocks V).filter (fun B => B ∈ π) = π := by
        ext B
        exact mem_filter.trans ⟨And.right,fun b => ⟨inc p b,b⟩⟩
      rw [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun B b => ?_
      rw [← sum_filter]
      symm
      refine sum_bij' (fun ρ _ => insert B ρ) (fun π _ => π.erase B) ?_ ?_ ?_ ?_ ?_
      · exact fun ρ p => mem_filter.mpr ⟨extend b p,mem_insert_self ..⟩
      · exact fun π p => remove (mem_filter.mp p).1 (mem_filter.mp p).2
      · exact fun ρ p => erase_insert (fresh b p)
      · exact fun π p => insert_erase (mem_filter.mp p).2
      · exact fun _ _ => rfl

def coeff (V : A) (d : ℕ) (π : Family) : ℝ :=
  (-1 : ℝ)^(V.card - π.card) * (Nat.factorial (π.card + d - 1) : ℝ)
def T (V : A) (d : ℕ) (w : A → ℝ) : ℝ :=
  ∑ π ∈ P V, coeff V d π * ∏ B ∈ π, w B
def base (V : A) (d : ℕ) := ∑ π ∈ P V, coeff V d π

lemma coeff_peel (b : B ∈ blocks V) (p : π ∈ P (V \ B)) (d : ℕ) :
    coeff V d (insert B π) = (-1 : ℝ)^(B.card - 1) * coeff (V \ B) (d+1) π := by
  have l := size p
  have r : 0 < B.card := card_pos.mpr (memB.mp b).2
  have u := card_le_card (memB.mp b).1
  have g := card_sdiff_of_subset (memB.mp b).1
  unfold coeff
  rw [card_insert_of_notMem (fresh b p),
    show V.card - (π.card+1) = (B.card-1) + ((V \ B).card - π.card) by omega,
    pow_add, mul_assoc,show π.card+1+d-1 = π.card+(d+1)-1 by omega]

lemma powers (V : A) (u v : ℝ) :
    (∑ B ∈ V.powerset, u^B.card * v^(V \ B).card) = (u+v)^V.card := by
  simpa using (prod_add (fun _ => u) (fun _ => v) V).symm

lemma partitions_empty : P ∅ = {∅} := by
  ext π
  rw [memP,mem_singleton]
  constructor
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun B b =>
      let ⟨i,hi⟩ := (h.1 B b).2
      notMem_empty i ((h.1 B b).1 hi)
  · rintro rfl
    simp

lemma atom_sum {i : ℕ} (h : i ∈ V) (g : A → ℝ) :
    (∑ B ∈ blocks V, if i ∈ B then g B else 0) =
    ∑ B ∈ (V.erase i).powerset, g (insert i B) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun B _ => insert i B) (fun B _ => B.erase i) ?_ ?_ ?_ ?_ ?_
  · intro B b
    exact mem_filter.mpr ⟨memB.mpr ⟨insert_subset h ((mem_powerset.mp b).trans (erase_subset ..)),
      insert_nonempty ..⟩,mem_insert_self ..⟩
  · intro B b
    exact mem_powerset.mpr (erase_subset_erase i (memB.mp (mem_filter.mp b).1).1)
  · intro B b
    exact erase_insert (fun p => notMem_erase i V (mem_powerset.mp b p))
  · intro B b
    exact insert_erase (mem_filter.mp b).2
  · exact fun _ _ => rfl
end BlockTransform

namespace BlockTransform
open Finset
variable {V B E : A} {π : Family} {d r : ℕ}

lemma base_recur {i : ℕ} (h : i ∈ V) (d : ℕ) :
    base V d = ∑ C ∈ (V.erase i).powerset, (-1 : ℝ)^C.card * base (V.erase i \ C) (d+1) := by
  let f := fun (π : Family) (B : A) => if i ∈ B then coeff V d π else 0
  calc
    _ = ∑ π ∈ P V, ∑ B ∈ π, f π B := by
      unfold base
      refine sum_congr rfl fun π p => ?_
      dsimp only [f]
      rw [← sum_filter,sum_const, (mem_filter.mp p).2.2 i h,one_smul]
    _ = ∑ B ∈ blocks V, if i ∈ B then (-1 : ℝ)^(B.card-1) * base (V \ B) (d+1) else 0 := by
      rw [marked V f]
      refine sum_congr rfl fun B b => ?_
      by_cases u : i ∈ B
      · simp only [f,u,↓reduceIte,base,mul_sum]
        exact sum_congr rfl fun π p => coeff_peel b p d
      · simp [f,u]
    _ = _ := by
      rw [atom_sum h (fun B => (-1 : ℝ)^(B.card-1) * base (V \ B) (d+1))]
      refine sum_congr rfl fun C c => ?_
      have n : i ∉ C := fun k => notMem_erase i V (mem_powerset.mp c k)
      have e : V \ insert i C = V.erase i \ C := by ext x; simp;tauto
      rw [card_insert_of_notMem n,Nat.add_sub_cancel,e]

lemma base_exact (V : A) (d : ℕ) : base V d =
    if d = 0 then (if V.card ≤ 1 then (1:ℝ) else 0)
    else (Nat.factorial (d-1) : ℝ) * (d : ℝ)^V.card := by
  induction V using Finset.strongInductionOn generalizing d with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · cases d <;> simp [base,partitions_empty,coeff]
    have hs {C : A} : V.erase i \ C ⊂ V :=
      Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hi)
    have step : base V d = (Nat.factorial d : ℝ) * (d : ℝ)^(V.erase i).card := by
      rw [base_recur hi]
      calc
        _ = (Nat.factorial d : ℝ) * ∑ C ∈ (V.erase i).powerset,
            (-1:ℝ)^C.card * ((d:ℝ)+1)^(V.erase i \ C).card := by
          rw [mul_sum]
          refine sum_congr rfl fun C _ => ?_
          rw [ih _ hs (d+1),if_neg (Nat.succ_ne_zero d),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
          ring
        _ = _ := by rw [powers,show (-1:ℝ)+(d+1) = d by ring]
    rw [step,card_erase_of_mem hi]
    have c := card_pos.mpr (show V.Nonempty from ⟨i,hi⟩)
    cases d with
    | zero =>
      by_cases e : V.card ≤ 1
      · simp [e,show V.card-1 = 0 by omega]
      · simp [e,zero_pow (show V.card-1 ≠ 0 by omega)]
    | succ u =>
      rw [if_neg (Nat.succ_ne_zero u),Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
      conv_rhs =>
        rw [show V.card = V.card-1+1 by omega,pow_succ]
      ring
end BlockTransform

namespace BlockTransform
open Finset
variable {V B E : A} {π : Family} {d r : ℕ}

def pick (u : A → ℝ) (π : Family) (r : ℕ) :=
  ∑ R ∈ π.powersetCard r, ∏ B ∈ R, u B
def term (V : A) (d r : ℕ) (u : A → ℝ) :=
  ∑ π ∈ P V, coeff V d π * pick u π r

lemma take_out (u : A → ℝ) (b : B ∈ π) (r : ℕ) :
    (∑ R ∈ π.powersetCard (r+1), if B ∈ R then ∏ E ∈ R, u E else 0)
      = u B * pick u (π.erase B) r := by
  unfold pick
  rw [← sum_filter,mul_sum]
  symm
  have avoid (R : Family) (h : R ∈ (π.erase B).powersetCard r) : B ∉ R :=
    fun e => notMem_erase B π ((mem_powersetCard.mp h).1 e)
  refine sum_bij' (fun R _ => insert B R) (fun R _ => R.erase B) ?_ ?_ ?_ ?_ ?_
  · intro R h
    obtain ⟨s,n⟩ := mem_powersetCard.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset b (s.trans (erase_subset ..)),?_⟩,mem_insert_self ..⟩
    rw [card_insert_of_notMem (avoid R h),n]
  · intro R h
    obtain ⟨p,v⟩ := mem_filter.mp h
    obtain ⟨s,n⟩ := mem_powersetCard.mp p
    exact mem_powersetCard.mpr ⟨erase_subset_erase B s,by rw [card_erase_of_mem v,n,Nat.add_sub_cancel]⟩
  · exact fun R h => erase_insert (avoid R h)
  · exact fun R h => insert_erase (mem_filter.mp h).2
  · exact fun R h => (prod_insert (avoid R h)).symm

lemma count_mark (u : A → ℝ) (π : Family) (r : ℕ) :
    ((r:ℝ)+1)*pick u π (r+1) = ∑ B ∈ π, u B * pick u (π.erase B) r := by
  calc
    _ = ∑ R ∈ π.powersetCard (r+1), ∑ B ∈ π,
        if B ∈ R then ∏ E ∈ R, u E else 0 := by
      unfold pick
      rw [mul_sum]
      refine sum_congr rfl fun R h => ?_
      obtain ⟨s,t⟩ := mem_powersetCard.mp h
      have eq : π.filter (fun B => B ∈ R) = R := by
        ext B
        exact mem_filter.trans ⟨And.right,fun b => ⟨s b,b⟩⟩
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,t,Nat.cast_add,Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ b => take_out u b r

lemma peel (V : A) (d r : ℕ) (u : A → ℝ) :
    ((r : ℝ)+1)*term V d (r+1) u =
    ∑ B ∈ blocks V, (-1:ℝ)^(B.card-1)*u B * term (V \ B) (d+1) r u := by
  let f := fun (π : Family) (B : A) => coeff V d π * (u B * pick u (π.erase B) r)
  calc
    _ = ∑ π ∈ P V, ∑ B ∈ π, f π B := by
      unfold term
      rw [mul_sum]
      refine sum_congr rfl fun π _ => ?_
      rw [mul_left_comm,count_mark,mul_sum]
    _ = _ := by
      rw [marked V f]
      refine sum_congr rfl fun B b => ?_
      rw [term,mul_sum]
      refine sum_congr rfl fun ρ p => ?_
      simp only [f,coeff_peel b p d,erase_insert (fresh b p)]
      ring

lemma zero_term (V : A) (d : ℕ) (u : A → ℝ) :
    term V d 0 u = base V d := by simp [term,pick,base]

def budget (V : A) (M : ℕ) (w : A → ℝ) :=
  ∀ R : Family, (∀ B ∈ R, B ⊆ V ∧ B.Nonempty ∧ w B ≠ 1) →
    (∀ B ∈ R, ∀ E ∈ R, B ≠ E → Disjoint B E) → R.card ≤ M

lemma expand (w : A → ℝ) {M : ℕ} (h : budget V M w) (d : ℕ) :
    T V d w = ∑ r ∈ range (M+1), term V d r (fun B => w B - 1) := by
  unfold T term
  rw [sum_comm]
  refine sum_congr rfl fun π p => ?_
  rw [← mul_sum]
  congr 1
  let u := fun B => w B - 1
  have q : (∏ B ∈ π, w B) = ∑ R ∈ π.powerset, ∏ B ∈ R, u B := by
    rw [← prod_one_add]
    exact prod_congr rfl fun B _ => by dsimp [u]; ring
  rw [q]
  symm
  calc
    _ = ∑ r ∈ range (M+1), ∑ R ∈ π.powerset, if R.card = r then ∏ B ∈ R, u B else 0 := by
      refine sum_congr rfl fun r _ => ?_
      have a : π.powersetCard r = π.powerset.filter fun R => R.card = r := by
        ext R
        simp
      rw [pick,a,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun R a => ?_
      by_cases z : (∏ B ∈ R, u B) = 0
      · simp [z]
      have s := mem_powerset.mp a
      have n : R.card ≤ M := by
        apply h
        · intro B b
          have c := (memP.mp p).1 B (s b)
          refine ⟨c.1,c.2,fun e => z (prod_eq_zero b ?_)⟩
          simp [u,e]
        · exact fun B b E e => (memP.mp p).2.2 B (s b) E (s e)
      rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le n))]
end BlockTransform

namespace BlockTransform
open Finset
variable {V B E : A} {π : Family} {d r : ℕ}

def small (V : A) (u : A → ℝ) := ∀ B ∈ blocks V, |u B| ≤ 1
def rad (d r : ℕ) : ℝ := d + 2*(r:ℝ)

lemma rad_pos (d r : ℕ) : 0 ≤ rad d r := by unfold rad; positivity
lemma rad_step (d r : ℕ) : rad d (r+1) = 1 + rad (d+1) r := by
  simp [rad];ring

-- Keep the empty block contribution. It pays for all earlier layers.
lemma advance {u : A → ℝ} (h : small V u) (d r : ℕ)
    (ih : ∀ B ∈ blocks V,
      (Nat.factorial r : ℝ) * |term (V \ B) (d+1) r u| ≤
        Nat.factorial (d+r) * (rad (d+1) r)^(V \ B).card) :
    (Nat.factorial (r+1) : ℝ) * |term V d (r+1) u| +
       Nat.factorial (d+r) * (rad (d+1) r)^V.card ≤
       Nat.factorial (d+r) * (rad d (r+1))^V.card := by
  let c := rad (d+1) r
  let f (B : A) := (-1:ℝ)^(B.card-1)*u B * term (V \ B) (d+1) r u
  have a : (Nat.factorial (r+1) : ℝ)*|term V d (r+1) u| =
      (Nat.factorial r : ℝ)*|∑ B ∈ blocks V, f B| := by
    change _ = _ * |∑ B ∈ blocks V, (-1:ℝ)^(B.card-1)*u B * term (V \ B) (d+1) r u|
    rw [← peel,abs_mul,abs_of_nonneg (show 0 ≤ (r:ℝ)+1 by positivity),Nat.factorial_succ]
    push_cast
    ring
  have b : (Nat.factorial r : ℝ)*|∑ B ∈ blocks V, f B| ≤
      Nat.factorial (d+r) * ∑ B ∈ blocks V, c^(V \ B).card := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f (blocks V))
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun B hb => le_trans ?_ (ih B hb)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp only [f,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h B hb)
  have p : (∑ B ∈ blocks V, c^(V \ B).card) + c^V.card = (1+c)^V.card := by
    have z := add_sum_erase V.powerset (fun B => c^(V \ B).card)
      (show ∅ ∈ V.powerset by simp)
    rw [add_comm,← powers]
    simpa only [blocks,sdiff_empty,one_pow,one_mul] using z
  rw [a,rad_step]
  exact (add_le_add_left b _).trans_eq (by rw [← mul_add,p])

lemma factorial_bound {u : A → ℝ} (h : small V u) (n : 0 < d+r) :
    (Nat.factorial r : ℝ)*|term V d r u| ≤
      Nat.factorial (d+r-1) * (rad d r)^V.card := by
  induction r generalizing V d with
  | zero =>
    have ne : d ≠ 0 := by omega
    rw [zero_term,base_exact,if_neg ne,abs_of_nonneg (by positivity)]
    simp [rad]
  | succ r ih =>
    have a := advance h d r (fun B b => by
      have h' : small (V \ B) u :=
        fun E e => h E (memB.mpr ⟨(memB.mp e).1.trans sdiff_subset,(memB.mp e).2⟩)
      simpa only [show d+1+r-1 = d+r by omega] using
        ih (d:=d+1) h' (by omega))
    rw [show d+r.succ-1 = d+r by omega]
    have hc := rad_pos (d+1) r
    exact (le_add_of_nonneg_right (by positivity)).trans a

lemma step_bound {u : A → ℝ} (h : small V u) (hd : d ≤ 1) (r : ℕ) :
    |term V d (r+1) u| + (rad (d+1) r)^V.card ≤ (rad d (r+1))^V.card := by
  have a := advance h d r (fun B b => by
    have h' : small (V \ B) u :=
      fun E e => h E (memB.mpr ⟨(memB.mp e).1.trans sdiff_subset,(memB.mp e).2⟩)
    simpa only [show d+1+r-1 = d+r by omega] using
      factorial_bound (r:=r) (d:=d+1) h' (by omega))
  have m : (Nat.factorial (d+r) : ℝ) ≤ Nat.factorial (r+1) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have p : (0:ℝ) < Nat.factorial (d+r) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left _ p
  rw [mul_add]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right m (abs_nonneg _)) _).trans a

end BlockTransform

namespace BlockTransform
open Finset
variable {V B E : A} {π : Family} {d r : ℕ}

def cap (V : A) (d M : ℕ) : ℝ :=
  if d+M = 0 then (if V.card ≤ 1 then 1 else 0)
  else (rad d M)^V.card

lemma cap_le (V : A) (d r : ℕ) : cap V d r ≤ (rad (d+1) r)^V.card := by
  have h : rad (d+1) r = rad d r + 1 := by simp [rad];ring
  have n := rad_pos d r
  rw [h,cap]
  split
  · refine le_trans (b:=1) ?_ (one_le_pow₀ (by linarith))
    split <;> norm_num
  exact pow_le_pow_left₀ n (by linarith) _

lemma cumulative {u : A → ℝ} (h : small V u) (hd : d ≤ 1) (M : ℕ) :
    |∑ r ∈ range (M+1), term V d r u| ≤ cap V d M := by
  induction M with
  | zero =>
    rw [sum_range_one,zero_term,base_exact]
    interval_cases d
    · simp [cap]
      split <;> norm_num
    · simp [cap,rad]
  | succ M ih =>
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm,cap,if_neg (show d+M.succ ≠ 0 by omega)]
    exact (add_le_add_right (ih.trans (cap_le V d M)) _).trans (step_bound h hd M)

/-- No factor depending on the number of layers is necessary. -/
theorem bounded {M : ℕ} (w : A → ℝ) (hd : d ≤ 1)
    (hw : ∀ B ∈ blocks V, |w B - 1| ≤ 1) (hm : budget V M w) :
    |T V d w| ≤ cap V d M := by
  rw [expand w hm]
  exact cumulative hw hd M

theorem unit (V : A) (d : ℕ) : T V d (fun _ => 1) =
    if d = 0 then (if V.card ≤ 1 then (1:ℝ) else 0)
    else (Nat.factorial (d-1) : ℝ) * (d:ℝ)^V.card := by
  simpa [T,base] using base_exact V d

end BlockTransform
open BlockTransform in
theorem Conjectures.Goldbach.RoughFactorialCancellationWithExceptionalBlocks : (by
  classical
  exact
    ∀ V : Finset ℕ,
    let P := fun V : Finset ℕ =>
      V.powerset.powerset.filter (fun π =>
        ∅ ∉ π ∧ ∀ i ∈ V, (π.filter (fun B => i ∈ B)).card = 1)
    let T := fun (d : ℕ) (w : Finset ℕ → ℝ) =>
      ∑ π ∈ P V,
        (-1 : ℝ)^(V.card - π.card) * (Nat.factorial (π.card + d - 1) : ℝ) *
          ∏ B ∈ π, w B
    (∀ d : ℕ, T d (fun _ => 1) =
        if d = 0 then (if V.card ≤ 1 then (1 : ℝ) else 0)
        else (Nat.factorial (d - 1) : ℝ) * (d : ℝ)^V.card) ∧
    (∀ (w : Finset ℕ → ℝ) (M d : ℕ), d ≤ 1 →
      (∀ B ∈ V.powerset, B.Nonempty → w B ∈ Set.Icc (0 : ℝ) 1) →
      (∀ R : Finset (Finset ℕ),
        (∀ B ∈ R, B ⊆ V ∧ B.Nonempty ∧ w B ≠ 1) →
        (∀ B ∈ R, ∀ E ∈ R, B ≠ E → Disjoint B E) → R.card ≤ M) →
      |T d w| ≤
        if d + M = 0 then (if V.card ≤ 1 then (1 : ℝ) else 0)
        else ((M : ℝ) + 1) * ((d : ℝ) + 2 * (M : ℝ))^V.card)) := by
  classical
  intro V p t
  refine ⟨unit V,?_⟩
  intro w M d hd hw hm
  have a : ∀ B ∈ blocks V, |w B-1| ≤ 1 := by
    intro B b
    have h := hw B (Finset.mem_powerset.mpr (memB.mp b).1) (memB.mp b).2
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  refine (bounded w hd a hm).trans ?_
  rw [cap]
  split
  · exact le_rfl
  · unfold rad
    exact le_mul_of_one_le_left (by positivity) (by simp)
