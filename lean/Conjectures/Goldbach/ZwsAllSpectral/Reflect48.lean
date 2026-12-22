import Conjectures.Goldbach.ZwsAllSpectral.Reflect46
import Conjectures.Goldbach.ZwsAllSpectral.Reflect47

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold.Domain
set_option maxHeartbeats 4000000 in
theorem active : ∀ j : Fin 105, hiBits j.val ≠ 0 → pass j.val 0 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem audited : Signed := by
  intro j hj
  obtain ⟨i,hi⟩ := Seq.Project.unit_surj j (active j hj)
  rw [←hi]
  have hi' : i.val < 48 := i.isLt
  generalize i.val = z at hi' ⊢
  interval_cases z
  · exact shared00
  · exact shared01
  · exact shared02
  · exact shared03
  · exact shared04
  · exact shared05
  · exact shared06
  · exact shared07
  · exact shared08
  · exact shared09
  · exact shared10
  · exact shared11
  · exact shared12
  · exact shared13
  · exact shared14
  · exact shared15
  · exact shared16
  · exact shared17
  · exact shared18
  · exact shared19
  · exact shared20
  · exact shared21
  · exact shared22
  · exact shared23
  · exact shared24
  · exact shared25
  · exact shared26
  · exact shared27
  · exact shared28
  · exact shared29
  · exact shared30
  · exact shared31
  · exact shared32
  · exact shared33
  · exact shared34
  · exact shared35
  · exact shared36
  · exact shared37
  · exact shared38
  · exact shared39
  · exact shared40
  · exact shared41
  · exact shared42
  · exact shared43
  · exact shared44
  · exact shared45
  · exact shared46
  · exact shared47
end SignedReflection.Reciprocal.Micro.Joint.Fold.Domain
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Wide
open Finset
variable {a : Book} {u j r g t lo : ℕ} {l : List ℕ}
def radix : ℕ := 8
noncomputable def cut (r d b : ℕ) : List ℕ → List ℕ :=
  List.rec (motive:=fun _ => List ℕ) [] fun x _ z =>
    bif Nat.beq (Nat.div (Nat.mod (Nat.mod x 4194304) r) d) b then x :: z else z
theorem cut_step (r d b x : ℕ) (l : List ℕ) :
    cut r d b (x :: l) =
      (bif Nat.beq (primeOf x  %  r / d) b then x :: cut r d b l else cut r d b l) := rfl
noncomputable def pour (a : Book) (r d : ℕ) : List ℕ → ℕ :=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ z =>
    let p := Nat.mod x 4194304
    let k := Nat.sub (Nat.div x 4194304) a.y
    Nat.add (Nat.shiftLeft (Nat.div E p)
      (Nat.mul 88 (Nat.add k (Nat.mul a.len (Nat.mod (Nat.mod p r) d))))) z)
theorem pour_step (a : Book) (r d x : ℕ) (xs : List ℕ) :
    pour a r d (x :: xs) = ((E / primeOf x) <<< (88 *
      (binOf x - a.y + a.len * (primeOf x  %  r  %  d)))) + pour a r d xs := rfl
theorem pour_nil (a : Book) (r d : ℕ) : pour a r d [] = 0 := rfl
def column (a : Book) (b z : ℕ) :=
  Nat.land (Nat.shiftRight z (Nat.mul (Nat.mul 88 a.len) b))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 88 a.len)) 1)
noncomputable def columnMass (a : Book) (p : ℕ) := E / p * R ^ (bin p - a.y)
lemma bucket (b : ℕ) : cut r radix b l =
    l.filter (fun x => decide (primeOf x  %  r / radix = b)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [cut_step,ih,List.filter_cons]
    by_cases h : primeOf x  %  r / radix = b
    · simp [h]
    · have hn : Nat.beq (primeOf x  %  r / radix) b = false := by
        exact Bool.eq_false_iff.mpr (fun e => h (Nat.eq_of_beq_eq_true e))
      simp [h,hn]
lemma cut_ok (h : check a u j lo l = true) (b : ℕ) :
    check a u j lo (cut r radix b l) = true := by
  rw [bucket]
  suffices ∀ lo' ≤ lo, check a u j lo'
      (l.filter (fun x => decide (primeOf x  %  r / radix = b))) = true from this _ le_rfl
  induction l generalizing lo with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro d hd
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.filter_cons]
    split
    · simp only [check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨hd.trans_lt h.1.1,h.1.2⟩,ih h.2 _ le_rfl⟩
    exact ih h.2 _ (hd.trans h.1.1.le)
lemma bucket_iff {p b : ℕ} :
    p ∈ draws (cut r radix b l) ↔ p ∈ draws l ∧ p  %  r / radix = b := by
  simp only [bucket,draws,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h⟩
  rintro ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,h⟩,rfl⟩
set_option maxHeartbeats 2300000 in
lemma weight_cap (hc : check a u j lo l = true) :
    (∑ p ∈ draws l, columnMass a p) < R ^ a.len := by
  have hr : 0 < R := by decide
  by_cases he : draws l = ∅
  · simpa only [he,sum_empty] using pow_pos hr a.len
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hs := (check_spec hc).1
  have hy : 0 < a.len := by
    obtain ⟨_,_,_,_,h₁,h₂⟩ := hs p hp
    unfold Ext.Data.len
    omega
  have hsize : (draws l).card ≤ 4194304 := by
    refine le_trans (card_le_card (t:=range 4194304) ?_) (card_range _).le
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  calc
    _ ≤ ∑ _p ∈ draws l, E * R ^ (a.len - 1) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨_,_,_,_,hb₁,hb₂⟩ := hs b hb
      refine Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.pow_le_pow_right hr ?_)
      unfold Ext.Data.len
      omega
    _ = ((draws l).card * E) * R ^ (a.len-1) := by
      rw [sum_const,smul_eq_mul,mul_assoc]
    _ < R * R ^ (a.len-1) := by
      exact Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_le_mul_right E hsize).trans_lt (by decide)) (pow_pos hr _)
    _ = R ^ a.len := by rw [←pow_succ', Nat.sub_add_cancel hy]
set_option maxHeartbeats 2700000 in
lemma pour_eq (hc : check a u j lo l = true) :
    pour a r radix l = ∑ p ∈ draws l, columnMass a p * (R ^ a.len) ^ (p  %  r  %  radix) := by
  induction l generalizing lo with
  | nil => simp [draws,pour_nil]
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨_,hv⟩,hc⟩ := hc
    simp only [valid,decide_eq_true_eq] at hv
    obtain ⟨hp,hg,_,_,_,_,hm,ha,hb⟩ := hv
    have hpr := large_prime hp (Nat.mod_lt x (by decide)) hg
    have hk := exact_bin hpr hm ha hb
    have hn : primeOf x ∉ draws xs :=
      fun h => lt_irrefl _ ((check_spec hc).1 _ h).1
    rw [show draws (x::xs) = insert (primeOf x) (draws xs) by simp [draws],sum_insert hn,pour_step,ih hc]
    simp only [columnMass,hk,Nat.shiftLeft_eq,R,Nat.mul_add,pow_add,pow_mul,mul_assoc]
lemma column_eq (hc : check a u j lo l = true) (b : ℕ) :
    column a b (pour a r radix l) =
      ∑ p ∈ draws l, if p  %  r  %  radix = b then columnMass a p else 0 := by
  have h := read_any (pow_pos (by decide : 0 < R) a.len) (columnMass a)
    (fun p => p  %  r  %  radix) b (weight_cap hc)
  change ((pour a r radix l >>> (88 * a.len * b)) &&& ((1 <<< (88 * a.len)) - 1)) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pour_eq hc]
  simpa only [R,pow_mul] using h
noncomputable def sub (a : Book) (u r j b : ℕ) := cut r radix b (a.extra u j)
noncomputable def table (a : Book) (u r g j : ℕ) :=
  column a (Nat.mod (Nat.succ g) 8)
    (pour a r 8 (Project.look (sub a u r j) (Nat.div (Nat.succ g) 8)))
set_option maxHeartbeats 2100000 in
lemma table_eq (h : Sound a) (hu : u < a.q-1) (hj : j < 105) (hr : 0 < r) :
    table a u r g j = tab a u r g j := by
  have hc := h.checked ⟨u,hu⟩ ⟨j,hj⟩
  change column a ((g+1)  %  radix) (pour a r radix
      (Project.look (sub a u r j) ((g+1)/radix))) = _
  rw [Project.look_eq,sub,column_eq (cut_ok hc _),tab,(ticket_spec h hu hj).2]
  rw [←sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,bucket_iff,claim_iff,select,hr.ne',false_or]
  constructor
  · rintro ⟨⟨hp,hd⟩,hm⟩
    refine ⟨hp, ?_⟩
    calc
      p  %  r = radix * (p  %  r / radix) + p  %  r  %  radix := (Nat.div_add_mod _ _).symm
      _ = g+1 := by rw [hd,hm,Nat.div_add_mod]
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,congrArg (· / radix) he⟩,congrArg (·  %  radix) he⟩
noncomputable def fifteen (f : ℕ → ℕ) :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i z => Nat.add z (f i)) 15
lemma fifteen_eq (f : ℕ → ℕ) : fifteen f = vec 1 f 15 := by
  suffices ∀ n : ℕ, Nat.rec (motive:=fun _ => ℕ) 0 (fun i z => Nat.add z (f i)) n =
      vec 1 f n from this 15
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vec,one_pow,mul_one]
    exact congrArg (· + f n) ih
noncomputable def mpool (a : Multi.Grid) (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i z => Cmp.greatest a.width (f i) z)
lemma mpool_eq (a : Multi.Grid) (f : ℕ → ℕ) (n : ℕ) :
    mpool a f n = Multi.pool a f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Cmp.greatest a.width (f n)) ih
noncomputable def cash (a : Book) (t u r g : ℕ) :=
  fifteen (fun i => Project.lookup (table a u r g) (Project.slot t i))
noncomputable def excess (a : Book) (w t u r : ℕ) :=
  mpool a.toGrid (fun g => Nat.mul (cash a t u r g) (vec R (lane32 w) 128)) (r-1)
noncomputable def cost (a : Book) (w t u : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::l => Nat.add (excess a w t u r) (cost a w t u l)
noncomputable def quickSum (a : Book) : List ℕ → ℕ :=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ z =>
    Nat.add (Nat.shiftLeft (Nat.div E (Nat.mod x 4194304))
      (Nat.mul 88 (Nat.sub (Nat.div x 4194304) a.y))) z)
lemma quick_eq (a : Book) (l : List ℕ) : quickSum a l = charge a.toData l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((E / primeOf x) <<< (88 * (binOf x-a.y))) + quickSum a l = _
    rw [ih,charge,Nat.shiftLeft_eq,pow_mul]
    rfl
noncomputable def rapidRow (a : Book) (u j : ℕ) := quickSum a (a.extra u j)
noncomputable def rapid (a : Book) (t u : ℕ) :=
  fifteen (fun i => Project.lookup (rapidRow a u) (Project.slot t i))
lemma rapid_eq (a : Book) (t u : ℕ) : rapid a t u = Project.cash3 a t u 0 0 := by
  rw [rapid,fifteen_eq,Project.cash3]
  simp only [Project.lookup_eq,rapidRow,quick_eq,Project.tab3,ite_true]
noncomputable def rebateWide (a : Book) (w t u : ℕ) (l : List ℕ) :=
  Multi.Third.diff a.width (rapid a t u * vec R (lane32 w) 128) (cost a w t u l)
lemma cash_eq (h : Sound a) (hu : u < a.q-1) (ht : t < 105) (hr : 0 < r) :
    cash a t u r g = Project.cash3 a t u r g := by
  rw [cash,fifteen_eq,Project.cash3,vec_one,vec_one]
  refine sum_congr rfl fun i hi => ?_
  rw [Project.lookup_eq,Project.lookup_eq,Project.tab3_eq]
  exact table_eq h hu (Project.slot_small ⟨t,ht⟩ ⟨i,mem_range.mp hi⟩) hr
lemma samePool (a : Multi.Grid) {f h : ℕ → ℕ} {n : ℕ}
    (e : ∀ i < n, f i = h i) : Multi.pool a f n = Multi.pool a h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Multi.pool,Multi.pool,e _ (Nat.lt_succ_self n),ih (fun i hi => e i (by omega))]
lemma cost_eq (h : Sound a) (hu : u < a.q-1) (ht : t < 105) (w : ℕ) (l : List ℕ) :
    cost a w t u l = Project.cost3 a w t u l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [cost,Project.cost3,ih,excess,mpool_eq,Project.excess3]
    apply congrArg (· + Project.cost3 a w t u l)
    apply samePool
    intro g hg
    rw [cash_eq h hu ht (by omega : 0 < r)]
    rfl
theorem rebate_eq (h : Sound a) (hu : u < a.q-1) (ht : t < 105)
    (ha : pass t 0 = true) (w : ℕ) (l : List ℕ) :
    rebateWide a w t u l = rebate a w t u l := by
  rw [←Project.rebate3_eq h hu ht ha,rebateWide,Project.rebate3,rapid_eq,cost_eq h hu ht]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Wide
end
