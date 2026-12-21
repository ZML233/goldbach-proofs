import Mathlib
import Conjectures.ArxivProblems.CoverSchedule.Core

namespace SC21
open Finset
open scoped Classical
noncomputable section

def generated {n : ℕ} (C : Pt n → Pt n) (T : Pt n) : Prop :=
  ∀ v ∈ T, ∃ U ⊂ T, v ∈ C U

namespace GenTail

variable {n d l r : ℕ} {C : Pt n → Pt n} {A T U M : Pt n}

-- To enlarge a generated subfamily, use the smallest source with an output
-- outside the current set. All points in that source have already been reached.
lemma extend (hc : ∀ U, C U ≠ ∅ → generated C U) (g : generated C T)
    (a : A ⊆ T) (small : A.card < T.card) :
    ∃ v ∈ T, v ∉ A ∧ ∃ U ⊆ A, v ∈ C U := by
  let F := T.powerset.filter fun U => ∃ v ∈ T, v ∉ A ∧ v ∈ C U
  have ne : F.Nonempty := by
    have st : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨a,fun e => small.ne (congrArg card e)⟩
    obtain ⟨v,vt,va⟩ := (ssubset_iff_of_subset a).mp st
    obtain ⟨U,u,y⟩ := g v vt
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr u.1,v,vt,va,y⟩⟩
  obtain ⟨U,hu,m⟩ := exists_min_image F card ne
  obtain ⟨u,v,vt,va,y⟩ := mem_filter.mp hu
  refine ⟨v,vt,va,U,?_,y⟩
  intro w hw
  by_contra wz
  obtain ⟨V,e,f⟩ := hc U (nonempty_iff_ne_empty.mp ⟨_,y⟩) w hw
  have ut := mem_powerset.mp u
  have vf : V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (e.1.trans ut),w,ut hw,wz,f⟩
  exact (card_lt_card e).not_ge (m V vf)

lemma generated_size (hc : ∀ U, C U ≠ ∅ → generated C U) (g : generated C T)
    (le : l ≤ T.card) : ∃ A ⊆ T, A.card = l ∧ generated C A := by
  induction l with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [generated]⟩
  | succ l ih =>
    obtain ⟨A,a,c,b⟩ := ih (by omega)
    obtain ⟨v,vt,va,U,u,y⟩ := extend hc g a (by omega)
    refine ⟨insert v A,insert_subset vt a,by rw [card_insert_of_notMem va,c],?_⟩
    have lift : ∀ V ⊆ A, V ⊂ insert v A := by
      intro V e
      exact ⟨e.trans (subset_insert _ _),fun t => va (e (t (mem_insert_self _ _)))⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|wa
    · exact ⟨U,lift U u,y⟩
    · obtain ⟨V,sub,bv⟩ := b w wa
      exact ⟨V,lift V sub.1,bv⟩

def knownPt (C : Pt n → Pt n) (r : ℕ) (T : Pt n) (v : Fin n) :=
  ∃ U ⊆ T, U.card < r ∧ v ∈ C U

def pool (C : Pt n → Pt n) (l r : ℕ) : Fam n :=
  univ.filter fun T => T.card ≤ l ∧ ∀ v ∈ T, knownPt C r T v

def prev (C : Pt n → Pt n) (r : ℕ) (T : Pt n) :=
  T.filter (knownPt C r T)

def batch (C : Pt n → Pt n) (r : ℕ) (A : Pt n) :=
  (A.powersetCard r).biUnion C

def count (d l r : ℕ) := l.choose r * (16*d^2)

lemma mpool : T ∈ pool C l r ↔ T.card ≤ l ∧ ∀ v ∈ T, knownPt C r T v := by
  simp only [pool,mem_filter,mem_univ,true_and]

lemma pool_zero (C : Pt n → Pt n) (l : ℕ) : pool C l 0 = {∅} := by
  ext T
  rw [mpool,mem_singleton]
  constructor
  · intro a
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨U,_,b,_⟩ := a.2 v hv
    omega
  · rintro rfl
    simp

lemma prev_sub (C : Pt n → Pt n) (r : ℕ) (T : Pt n) : prev C r T ⊆ T :=
  filter_subset _ _

lemma source_prev (hc : ∀ U, C U ≠ ∅ → generated C U) (u : U ⊆ T)
    (e : U.card ≤ r) {v : Fin n} (y : v ∈ C U) : U ⊆ prev C r T := by
  intro w hw
  obtain ⟨V,b,f⟩ := hc U (nonempty_iff_ne_empty.mp ⟨_,y⟩) w hw
  exact mem_filter.mpr ⟨u hw,V,b.1.trans u,(card_lt_card b).trans_le e,f⟩

lemma prev_mem (hc : ∀ U, C U ≠ ∅ → generated C U) (t : T ∈ pool C l (r+1)) :
    prev C r T ∈ pool C l r := by
  refine mpool.mpr ⟨(card_le_card (prev_sub _ _ _)).trans (mpool.mp t).1,?_⟩
  intro v hv
  obtain ⟨U,u,e,y⟩ := (mem_filter.mp hv).2
  exact ⟨U,source_prev hc u e.le y,e,y⟩

lemma new_sub (hc : ∀ U, C U ≠ ∅ → generated C U) (t : T ∈ pool C l (r+1)) :
    T \ prev C r T ⊆ batch C r (prev C r T) := by
  intro v hv
  obtain ⟨vt,vp⟩ := mem_sdiff.mp hv
  obtain ⟨U,u,e,y⟩ := (mpool.mp t).2 v vt
  have a : ¬ U.card < r := fun b => vp (mem_filter.mpr ⟨vt,U,u,b,y⟩)
  exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr
    ⟨source_prev hc u (by omega) y,by omega⟩,y⟩

lemma batch_cap (hs : ∀ U, (C U).card ≤ 16*d^2) (a : A ∈ pool C l r) :
    (batch C r A).card ≤ count d l r := by
  refine (card_biUnion_le_card_mul (A.powersetCard r) C (16*d^2) (fun U _ => hs U)).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose r (mpool.mp a).1)

def mass (F : Fam n) (M : Pt n) (x : ℝ) :=
  ∑ T ∈ F with T ⊆ M, x ^ T.card

lemma grow (hc : ∀ U, C U ≠ ∅ → generated C U) (hs : ∀ U, (C U).card ≤ 16*d^2)
    (l r : ℕ) (M : Pt n) {x : ℝ} (xp : 0 ≤ x) :
    mass (pool C l (r+1)) M x ≤ mass (pool C l r) M x * (1+x)^count d l r := by
  unfold mass
  rw [sum_mul]
  apply coverSum (prev C r)
  · intro T ht
    obtain ⟨t,y⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨prev_mem hc t,(prev_sub _ _ _).trans y⟩
  · intro A _; positivity
  intro A ha
  let F := (pool C l (r+1)).filter (fun T => T ⊆ M) |>.filter (fun T => prev C r T = A)
  have at' (T : Pt n) (t : T ∈ F) : A ⊆ T := by
    rw [←(mem_filter.mp t).2]; exact prev_sub _ _ _
  calc
    _ = ∑ T ∈ F, x ^ A.card * x ^ (T \ A).card := by
      refine sum_congr ?_ fun T ht => ?_
      · ext; simp only [F,mem_filter]
      rw [mul_comm,←pow_add,card_sdiff_add_card_eq_card (at' T (by simpa only [F,mem_filter] using ht))]
    _ = ∑ U ∈ F.image (fun T => T \ A), x ^ A.card * x ^ U.card := by
      rw [sum_image]
      intro T ht Q hq e
      change T \ A = Q \ A at e
      rw [← sdiff_union_of_subset (at' T ht),e,sdiff_union_of_subset (at' Q hq)]
    _ ≤ ∑ U ∈ (batch C r A).powerset, x ^ A.card * x ^ U.card := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ?_) (fun _ _ _ => by positivity)
      intro T ht
      obtain ⟨t,e⟩ := mem_filter.mp ht
      rw [mem_powerset,←e]
      exact new_sub hc (mem_filter.mp t).1
    _ ≤ _ := by
      rw [←mul_sum,sumPow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (batch_cap hs (mem_filter.mp ha).1)) (by positivity)

end GenTail
end
end SC21

namespace SC21.GenTail
open Finset
open scoped Classical
noncomputable section
variable {n d N l r k j : ℕ}

def chance (d N l k : ℕ) := if k = 2*l then beta d N l else theta d
def value (d N l k : ℕ) : ℝ :=
  if k = 2*l+1 then 256*2^((N+l-1)/l) else 256 * theta d ^ (2*l+1-k)

lemma keep_succ (T : Pt n) (Z : Hist n) (k : ℕ) :
    T ⊆ keep (k+1) Z ↔ T ⊆ layer k false Z ∧ T ⊆ keep k Z := by
  constructor
  · intro a
    exact ⟨a.trans (keep_layer (by omega) Z),a.trans (keep_anti (by omega) Z)⟩
  · rintro ⟨b,c⟩ v hv
    refine in_keep.mpr fun i hi => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact in_keep.mp (c hv) _ h
    · rw [h]; exact in_layer.mp (b hv)

lemma chance_row (h : Stage d N l) (hk : k ≤ 2*l) (T : Pt n)
    (f : Hist n → ℝ) (kf : Known k f) :
    rolls n h (fun Z => ind (T ⊆ layer k false Z) * f Z) =
      chance d N l k ^ T.card * rolls n h f := by
  unfold rolls
  simp_rw [←row_sub]
  rw [coins_force (row_ticks (Nat.lt_succ_of_le hk) false T) f]
  · have e (x : Bit n) (hx : x ∈ row k false T) : bits d N l x = chance d N l k := by
      obtain ⟨a,b,_⟩ := in_row.mp hx
      simp [bits,chance,a,b]
    rw [prod_congr rfl e,prod_const,row,card_image_of_injective]
    intro u v eq
    simpa using eq
  · intro X _ Y hy
    exact kf (past_add X (fun _ a => (in_row.mp (hy a)).1.ge))

lemma mass_sum (F : Fam n) (M : Pt n) (x : ℝ) :
    mass F M x = ∑ T : Pt n, ind (T ∈ F ∧ T ⊆ M) * x^T.card := by
  unfold mass
  rw [ind_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext; simp

lemma next_mass (h : Stage d N l) (hk : k ≤ 2*l) {F : Hist n → Fam n}
    (kf : Known k F) (x : ℝ) :
    rolls n h (fun Z => mass (F Z) (keep (k+1) Z) x) =
      rolls n h (fun Z => mass (F Z) (keep k Z) (x * chance d N l k)) := by
  simp_rw [mass_sum]
  rw [Avg.sum,Avg.sum]
  refine sum_congr rfl fun T _ => ?_
  let f := fun Z => ind (T ∈ F Z ∧ T ⊆ keep k Z) * x^T.card
  have a : Known k f := by
    intro Z W e
    unfold f
    rw [kf e,e.keq le_rfl]
  calc
    _ = rolls n h (fun Z => ind (T ⊆ layer k false Z) * f Z) := by
      refine Avg.congr _ fun Z _ => ?_
      rw [keep_succ,show (T ∈ F Z ∧ T ⊆ layer k false Z ∧ T ⊆ keep k Z) =
          (T ⊆ layer k false Z ∧ T ∈ F Z ∧ T ⊆ keep k Z) by apply propext; tauto,
        ind_mul,mul_assoc]
    _ = _ := by
      rw [chance_row h hk T f a,←Avg.mul]
      refine Avg.congr _ fun Z _ => ?_
      unfold f
      rw [mul_pow]
      ring

lemma value_step (d N : ℕ) (hk : k ≤ 2*l) :
    value d N l (k+1) * chance d N l k = value d N l k := by
  by_cases e : k = 2*l
  · subst k
    rw [value,ite_eq_left rfl,chance,ite_eq_left rfl,value,
        ite_eq_right (by omega : 2*l ≠ 2*l+1),show 2*l+1-2*l = 1 by omega,pow_one,beta]
    let a := (N+l-1)/l
    rw [show (1/2:ℝ)^a = 1/2^a by rw [div_pow,one_pow]]
    change 256 * 2^a * (theta d * (1/(2:ℝ)^a)) = 256 * theta d
    field_simp
  · rw [value,ite_eq_right (by omega : k+1 ≠ 2*l+1),chance,ite_eq_right e,
      value,ite_eq_right (by omega : k ≠ 2*l+1),mul_assoc,←pow_succ]
    rw [show 2*l+1-(k+1)+1 = 2*l+1-k by omega]

lemma move_mass (h : Stage d N l) (hk : k ≤ 2*l+1) (jk : j ≤ k)
    {F : Hist n → Fam n} (kj : Known j F) :
    rolls n h (fun Z => mass (F Z) (keep k Z) (value d N l k)) =
      rolls n h (fun Z => mass (F Z) (keep j Z) (value d N l j)) := by
  induction k, jk using Nat.le_induction with
  | base => rfl
  | succ k jk ih =>
    have a : Known k F := fun _ _ e => kj (e.cut jk)
    rw [next_mass h (show k ≤ 2*l by omega) a,value_step d N (by omega)]
    exact ih (by omega)

lemma pool_known {C : Hist n → Pt n → Pt n}
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U)) (lo : 2*r ≤ k+1) :
    Known k (fun Z => pool (C Z) l r) := by
  intro Z W e
  have eq (T : Pt n) (v : Fin n) : knownPt (C Z) r T v ↔ knownPt (C W) r T v := by
    refine exists_congr fun U => ?_
    by_cases t : U.card < r
    · rw [show C Z U = C W U from hK U (e.cut (by omega : 2*U.card+1 ≤ k))]
    · simp [t]
  ext T
  simp only [mpool,eq]

end
end SC21.GenTail

namespace SC21
open Finset
open scoped Classical
noncomputable section

namespace GenTail

variable {n d N l r : ℕ}

lemma increment (h : Stage d N l) (rl : r < l) :
    (1+value d N l (2*r+1))^count d l r ≤ Real.exp (1/(2*(d:ℝ))) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have vp : 0 ≤ value d N l (2*r+1) := by
    unfold value
    have := h.tp
    split <;> positivity
  refine (pow_le_pow_left₀ (by positivity)
    (show 1+value d N l (2*r+1) ≤ Real.exp (value d N l (2*r+1))
      by linarith [Real.add_one_le_exp (value d N l (2*r+1))]) _).trans ?_
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  let j := l-r
  have c : (count d l r:ℝ) ≤ (d:ℝ)^j * (16*d^2) := by
    have a : l.choose r ≤ d^j := by
      rw [←Nat.choose_symm rl.le]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.hld j)
    unfold count
    exact_mod_cast Nat.mul_le_mul_right (16*d^2) a
  have big := h.dg
  have e : (count d l r:ℝ) * 256 * (2*(d:ℝ)) ≤ DD d ^ (4*(2*l+1-(2*r+1))) := by
    calc
      _ ≤ (d:ℝ)^j * (16*d^2) * 256 * (2*(d:ℝ)) := by gcongr
      _ = 8192 * (d:ℝ)^(3+j) := by rw [pow_add];ring
      _ ≤ DD d ^ (3+j) := by
        unfold DD
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (by norm_num : (8192:ℝ) ≤ 256^3)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold j; omega)
  rw [value,ite_eq_right (by omega : 2*r+1 ≠ 2*l+1),theta,←pow_mul,
    div_pow,one_pow,←mul_assoc,←div_eq_mul_one_div,
    div_le_div_iff₀ (pow_pos h.dp _) (by positivity),one_mul]
  exact e

lemma potential (h : Stage d N l) (C : Hist n → Pt n → Pt n)
    (hC : ∀ Z U, (C Z U).card ≤ 16*d^2)
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U))
    (hc : ∀ Z U, C Z U ≠ ∅ → generated (C Z) U) (r : ℕ) (rl : r ≤ l) :
    rolls n h (fun Z => mass (pool (C Z) l r) (keep (2*l+1) Z)
      (value d N l (2*l+1))) ≤ Real.exp (r * (1/(2*(d:ℝ)))) := by
  induction r with
  | zero =>
    have a (Z : Hist n) : mass (pool (C Z) l 0) (keep (2*l+1) Z)
        (value d N l (2*l+1)) = 1 := by simp [pool_zero,mass,sum_filter]
    simp_rw [a,Avg.const]
    norm_num
  | succ r ih =>
    have q := ih (by omega)
    have a := pool_known (l:=l) (r:=r) (k:=2*r+1) hK (by omega)
    have b := pool_known (l:=l) (r:=r+1) (k:=2*r+1) hK (by omega)
    have e : 2*r+1 ≤ 2*l+1 := by omega
    rw [move_mass h le_rfl e a] at q
    rw [move_mass h le_rfl e b]
    let v := value d N l (2*r+1)
    have vp : 0 ≤ v := by
      unfold v value
      have := h.tp
      split <;> positivity
    calc
      _ ≤ rolls n h (fun Z => mass (pool (C Z) l r) (keep (2*r+1) Z) v *
          (1+v)^count d l r) := by
        refine Avg.mono _ fun Z _ => grow (hc Z) (hC Z) _ _ _ vp
      _ ≤ Real.exp (r * (1/(2*(d:ℝ)))) * Real.exp (1/(2*(d:ℝ))) := by
        rw [Avg.mul']
        exact mul_le_mul q (increment h rl) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add,Nat.cast_succ,add_mul,one_mul]

lemma cap_exp (h : Stage d N l) :
    Real.exp (l * (1/(2*(d:ℝ)))) ≤ 2 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have a : (l:ℝ) * (1/(2*(d:ℝ))) ≤ 1/2 := by
    rw [←div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_le (α:=ℝ) |>.mpr h.hld]
  refine (Real.exp_le_exp.mpr a).trans ?_
  have b := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at b
  linarith

lemma terminal (h : Stage d N l) :
    2 ≤ rare N / 100 * value d N l (2*l+1)^l := by
  have k := (Nat.div_lt_iff_lt_mul h.hl).mp (Nat.lt_succ_self ((N+l-1)/l))
  rw [Nat.succ_mul] at k
  have e : N ≤ (N+l-1)/l * l := by omega
  have a : (200:ℝ) ≤ 256^l :=
    le_trans (by norm_num : (200:ℝ) ≤ 256^1) (pow_le_pow_right₀ (by norm_num) h.hl)
  have b : (2:ℝ)^N ≤ 2^((N+l-1)/l*l) := pow_le_pow_right₀ (by norm_num) e
  rw [value,ite_eq_left rfl,mul_pow,←pow_mul,rare,div_pow,one_pow]
  field_simp
  nlinarith [mul_le_mul a b (by positivity) (by positivity)]

lemma capture {C : Pt n → Pt n} (hc : ∀ U, C U ≠ ∅ → generated C U)
    (l : ℕ) (M : Pt n) {x : ℝ} (xp : 0 ≤ x) :
    ind (∃ T ⊆ M, l ≤ T.card ∧ generated C T) * x^l ≤ mass (pool C l l) M x := by
  by_cases a : ∃ T ⊆ M, l ≤ T.card ∧ generated C T
  · rw [ind_of a,one_mul]
    obtain ⟨T,t,s,g⟩ := a
    obtain ⟨A,u,c,b⟩ := generated_size hc g s
    have q : A ∈ pool C l l := by
      refine mpool.mpr ⟨c.le,fun v hv => ?_⟩
      obtain ⟨U,ua,y⟩ := b v hv
      exact ⟨U,ua.1,(card_lt_card ua).trans_le c.le,y⟩
    refine le_trans (le_of_eq (congrArg (fun k : ℕ => x^k) c.symm)) ?_
    have ha : A ∈ (pool C l l).filter (fun V => V ⊆ M) := mem_filter.mpr ⟨q,u.trans t⟩
    exact single_le_sum (f:=fun U => x^U.card) (fun _ _ => by positivity) ha
  · rw [ind_not a,zero_mul]
    exact sum_nonneg fun _ _ => pow_nonneg xp _

end GenTail

open GenTail in
theorem gen_tail {n d N l : ℕ} (h : Stage d N l)
    (C : Hist n → Pt n → Pt n)
    (hC : ∀ Z U, (C Z U).card ≤ 16*d^2)
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U))
    (hc : ∀ Z U, C Z U ≠ ∅ → generated (C Z) U) :
    rolls n h (fun Z => ind (∃ T ⊆ finalR l Z, l ≤ T.card ∧ generated (C Z) T)) ≤
      rare N / 100 := by
  have vp : 0 < value d N l (2*l+1) := by rw [value,ite_eq_left rfl]; positivity
  apply le_of_mul_le_mul_right _ (pow_pos vp l)
  rw [←Avg.mul']
  exact (Avg.mono _ fun Z _ => capture (hc Z) l (finalR l Z) vp.le).trans
    ((potential h C hC hK hc l le_rfl).trans ((cap_exp h).trans (terminal h)))

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d N l : ℕ} {h : Stage d N l}
variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}

variable {q : Bool} {J : Pt n}
lemma view_sub (q : Bool) (l : ℕ) (Z : Hist n) : seenB q l Z ⊆ keep (2*l+1) Z := by
  cases q <;> simp [seenB,finalR]

lemma view_line (hm : m ≤ 2*l) (hv : v ∈ seenB q l Z) : line i m v ⊆ Z :=
  keep_line (keep_anti (by omega : m ≤ 2*l+1) Z (view_sub q l Z hv))

lemma view_add_aux (h : ∀ x ∈ W, x.2.1 = true) (q : Bool) (l : ℕ) (Z : Hist n) :
    seenB q l (Z ∪ W) = seenB q l Z := by
  have e (j : ℕ) (u : Fin n) : (j,false,u) ∉ W := by
    intro a; exact Bool.false_ne_true (h _ a)
  ext u
  cases q <;> simp [seenB,finalR,in_keep,e]

lemma view_add_else (h : ∀ x ∈ W, x.2.2 = v) (q : Bool) (l : ℕ) (Z : Hist n)
    {u : Fin n} (hu : u ≠ v) :
    u ∈ seenB q l (Z ∪ W) ↔ u ∈ seenB q l Z := by
  have e (j : ℕ) : (j,false,u) ∉ W := fun a => hu (h _ a)
  cases q <;> simp [seenB,finalR,in_keep,e]

lemma view_erase (h : ∀ x ∈ W, x.2.2 = v) (q : Bool) (l : ℕ) (Z : Hist n) :
    (seenB q l (Z ∪ W)).erase v = (seenB q l Z).erase v := by
  ext u; rw [mem_erase,mem_erase]
  exact and_congr_right fun hu => view_add_else h q l Z hu


lemma view_inter (h : ∀ x ∈ W, x.2.2 = v) (hv : v ∉ J) (q : Bool) (l : ℕ) (Z : Hist n) :
    J ∩ seenB q l (Z ∪ W) = J ∩ seenB q l Z := by
  ext u; rw [mem_inter,mem_inter]
  exact and_congr_right fun hu => view_add_else h q l Z (by rintro rfl; contradiction)

lemma live_other (h : ∀ x ∈ W, x.2.2 = v) (m : ℕ) (J : Pt n) (Z : Hist n) :
    live m (Z ∪ W) \ insert v J = live m Z \ insert v J := by
  ext u
  by_cases he : u = v
  · simp [he]
  have e (j : ℕ) (b : Bool) : (j,b,u) ∉ W := fun a => he (h _ a)
  simp [in_live,e]

lemma mask_miss (hv : v ∉ live m Z) (J : Pt n) :
    live m Z \ insert v J = live m Z \ J := by
  ext u
  by_cases h : u = v <;> simp [h,hv]

lemma aux_force (h : Stage d N l) (hi : i < 2*l) (v : Fin n) (F : Hist n → ℝ)
    (he : ∀ Z W : Hist n, W ⊆ {(i,true,v)} → F (Z ∪ W) = F Z) :
    rolls n h (fun Z => ind ((i,true,v) ∈ Z) * F Z) = (1-gamma d) * rolls n h F := by
  have tick : ({(i,true,v)} : Hist n) ⊆ ticks n (2*l+1) :=
    singleton_subset_iff.mpr (in_ticks.mpr (show i < 2*l+1 by omega))
  simpa only [rolls,singleton_subset_iff,prod_singleton,bits,ite_true] using
    coins_force (hp:=h.bits_bound) tick F (fun Z _ W a => he Z W a)


theorem one_pay : PayStep := by
  intro n d N l i m hi hm q f hf J v hv a ha hk h
  let A := rolls n h
  let B := seenB (n:=n) q l
  let W := fun Z => a Z * gamma d ^ (J ∩ B Z).card
  let g := fun Z => W Z * f (live m Z \ insert v J) ((B Z).erase v)
  let g' := fun Z => ind (v ∈ B Z) * (W Z * f (live m Z \ insert v J) (B Z))
  have wn' (Z) : 0 ≤ W Z := mul_nonneg (ha Z) (pow_nonneg h.gp.le _)
  have pn (Z) : 0 ≤ a Z * pay q d l m f J Z :=
    mul_nonneg (ha Z) (mul_nonneg (pow_nonneg h.gp.le _) (hf _ _))
  have gn (Z) : 0 ≤ g Z := mul_nonneg (wn' Z) (hf _ _)
  have gn' (Z) : 0 ≤ g' Z := mul_nonneg (ind_nn _) (mul_nonneg (wn' Z) (hf _ _))
  let R := line i m v
  have rs : R ⊆ ticks n (2*l+1) := line_ticks (by omega) _ _
  have feq : A (fun Z => ind (R ⊆ Z) * g Z) = theta d ^ (m-i) * A g := by
    unfold A rolls
    rw [coins_force rs,show (∏ x ∈ R, bits d N l x) = _ from bits_line hm v]
    intro X _ Y hy
    have u : ∀ x ∈ Y, x.2.2 = v := fun x hx => (in_line.mp (hy hx)).2.2.2
    have k : Past i (X ∪ Y) X :=
      past_add _ (fun x hx => (in_line.mp (hy hx)).1)
    unfold g W B
    rw [hk k, view_inter u hv,live_other u,view_erase u]
  have eeq : A (fun Z => ind ((i,true,v) ∈ Z) * g' Z) = (1-gamma d) * A g' := by
    refine aux_force h (hi.trans_le hm) v g' ?_
    intro X Y hy
    have hx (x) (b : x ∈ Y) := mem_singleton.mp (hy b)
    have u : ∀ x ∈ Y, x.2.2 = v := fun x b => by rw [hx x b]
    have t : ∀ x ∈ Y, x.2.1 = true := fun x b => by rw [hx x b]
    have k : Past i (X ∪ Y) X := past_add _ (fun x b => by rw [hx x b])
    unfold g' W B
    rw [hk k,view_add_aux t,live_other u]

  have lbound : A (fun Z => a Z * pay q d l m f (insert v J) Z) ≤ A g + gamma d * A g' := by
    rw [← A.mul,← A.add]
    apply A.mono
    intro Z _
    by_cases e : v ∈ B Z
    · have eq : insert v J ∩ B Z = insert v (J ∩ B Z) := by
        ext u; by_cases b : u = v <;> simp [b,e]
      refine le_add_of_nonneg_of_le (gn Z) ?_
      change a Z * (gamma d ^ (insert v J ∩ B Z).card *
        f (live m Z \ insert v J) (B Z)) ≤ _
      unfold g' W
      rw [eq, card_insert_of_notMem (by simp [hv]),pow_succ',ind_of e,one_mul]
      exact le_of_eq (by ring)
    · have eq : insert v J ∩ B Z = J ∩ B Z := by
        ext u; by_cases b : u = v <;> simp [b,e]
      change a Z * (gamma d ^ (insert v J ∩ B Z).card *
        f (live m Z \ insert v J) (B Z)) ≤ _
      unfold g' g W
      rw [eq,ind_not e,zero_mul,mul_zero,add_zero,erase_eq_of_notMem e,mul_assoc]
  have rbound : (A g - theta d ^ (m-i) * A g) + (A g' - (1-gamma d) * A g') ≤
      A (fun Z => a Z * pay q d l m f J Z) := by
    rw [← feq,← eeq,← A.sub,← A.sub,← A.add]
    apply A.mono
    intro Z _
    by_cases b : v ∈ B Z
    · have r : R ⊆ Z := view_line hm b
      rw [ind_of r,one_mul,sub_self,zero_add]
      by_cases u : (i,true,v) ∈ Z
      · rw [ind_of u,one_mul,sub_self]; exact pn Z
      · have nv : v ∉ live m Z := fun a => u (in_live.mp a i hi true)
        rw [ind_not u,zero_mul,sub_zero]
        unfold g' W
        rw [ind_of b,one_mul,mask_miss nv,mul_assoc]
        exact le_rfl
    · have eq : g' Z = 0 := by unfold g'; rw [ind_not b,zero_mul]
      rw [eq,mul_zero,sub_zero,add_zero]
      by_cases r : R ⊆ Z
      · rw [ind_of r,one_mul,sub_self]; exact pn Z
      · have nv : v ∉ live m Z := fun a => r (live_line a)
        rw [ind_not r,zero_mul,sub_zero]
        unfold g W
        rw [erase_eq_of_notMem b,mask_miss nv,mul_assoc]
        exact le_rfl

  have t := pow_le_one₀ h.tp.le h.tu (n:=m-i)
  refine (mul_le_mul_of_nonneg_left lbound (sub_nonneg.mpr t)).trans (le_trans ?_ rbound)
  have nz := mul_nonneg (pow_nonneg h.tp.le (m-i))
    (mul_nonneg h.gp.le (A.nonneg (f:=g') fun Z _ => gn' Z))
  linarith only [nz]

end
end SC21
