import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Lattice
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Traces

/- RawChain -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw
open LinearTheta

variable {p : ℕ} [Fact p.Prime] {B J : Type}
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : Option J} {k : Digit B J}

def slide (n : ℕ) (l : B) (j : Option J) (x : Index B J) : Index B J :=
  (fun i => x.1 i + if i = l then n else 0, fun v => x.2 v + if some v = j then n else 0)

lemma shift_injective (l : B) (j : Option J) : Function.Injective (shift l j) := by
  intro x y h
  apply Prod.ext
  · funext i
    exact Nat.add_right_cancel (congrArg (fun z => z.1 i) h :
      x.1 i + (if i=l then 1 else 0) = y.1 i + (if i=l then 1 else 0))
  funext v
  exact Nat.add_right_cancel (congrArg (fun z => z.2 v) h :
    x.2 v + (if some v=j then 1 else 0) = y.2 v + (if some v=j then 1 else 0))

def pull {R : Type} [Zero R] (l : B) (j : Option J) (f : Index B J → R) (y : Index B J) :=
  if h : ∃ z, shift l j z = y then f h.choose else 0

lemma pull_shift {R : Type} [Zero R] (l : B) (j : Option J) (f : Index B J → R)
    (x : Index B J) : pull l j f (shift l j x) = f x := by
  have h : ∃ z, shift l j z = shift l j x := ⟨x,rfl⟩
  rw [pull,dite_eq_left h,shift_injective l j h.choose_spec]

lemma pull_zero {R : Type} [Zero R] (f : Index B J → R)
    (h : ¬ ∃ z, shift l j z = y) : pull l j f y = 0 := dite_eq_right h

def bump (n : ℕ) (s : B × Option J) (k : Digit B J) : Digit B J :=
  fun u => k u + if u = s then n else 0

def dropAt (n : ℕ) (s : B × Option J) (k : Digit B J) : Digit B J :=
  fun u => k u - if u = s then n else 0

lemma drop_bump (n : ℕ) (s : B × Option J) (k : Digit B J) :
    dropAt n s (bump n s k) = k := by
  funext u
  simp [dropAt,bump]

lemma bump_drop {n : ℕ} {s : B × Option J} (h : n ≤ k s) :
    bump n s (dropAt n s k) = k := by
  funext u
  by_cases hu : u = s
  · simp [hu,bump,dropAt,Nat.sub_add_cancel h]
  simp [bump,dropAt,hu]

lemma bump_injective (n : ℕ) (s : B × Option J) : Function.Injective (bump n s) :=
  (show Function.LeftInverse (dropAt n s) (bump n s) from drop_bump n s).injective

variable [Fintype B] [Fintype J] {c : B → Option J → Bar p}

lemma advances_bump (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (n : ℕ) (l : B) (j : Option J) :
    advances p a x y (bump n (l,j) k) ↔ advances p a (slide n l j x) y k := by
  unfold advances
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = l
    · simp [bump,slide,h,sum_add_distrib,add_comm,add_left_comm,add_assoc]
    simp [bump,slide,h]
  apply forall_congr'
  intro v
  by_cases h : some v = j
  · simp [bump,slide,h,sum_add_distrib,add_comm,add_left_comm,add_assoc]
  simp [bump,slide,h]

lemma slide_carry (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (l : B) (j : Option J) :
    advances p a (slide p l j x) (shift l j y) k ↔ advances p a x y k := by
  unfold advances slide shift
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = l <;> simp [h,mul_add,← add_assoc]
  apply forall_congr'
  intro v
  by_cases h : some v = j <;> simp [h,mul_add,← add_assoc,add_right_comm] <;> omega

lemma advances.preimage (ha : ∀ v, a v < p) (h : advances p a (slide p l j x) y k) :
    ∃ z, shift l j z = y := by
  have hl : 0 < y.1 l := by
    by_contra! h₀
    have e := h.1 l
    simp [slide,show y.1 l = 0 by omega] at e
    have hp := (Fact.out : p.Prime).pos
    omega
  have hj (v : J) (hv : some v = j) : 0 < y.2 v := by
    by_contra! h₀
    have e := h.2 v
    simp [slide,hv,show y.2 v = 0 by omega] at e
    have hv' := ha v
    omega
  refine ⟨(fun i => y.1 i - if i = l then 1 else 0,
    fun v => y.2 v - if some v = j then 1 else 0),?_⟩
  apply Prod.ext
  · funext i
    by_cases hi : i=l
    · simp [shift,hi,Nat.sub_add_cancel hl]
    simp [shift,hi]
  funext v
  by_cases hv : some v=j
  · simp [shift,hv,Nat.sub_add_cancel (hj v hv)]
  simp [shift,hv]

lemma raw_carry (ha : ∀ v, a v < p) (c : B → Option J → Bar p)
    (l : B) (j : Option J) (x y : Index B J) :
    raw c a y (slide p l j x) = pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift]
    exact tsum_congr fun k => by simp only [slice,slide_carry]
  rw [pull_zero _ h,raw]
  have hz : slice c a y (slide p l j x) = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.preimage ha)
  simp [hz]

def atom (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) : ℂ_[p] :=
  co p (k s) * teichLift p (c s.1 s.2) ^ k s

def termBack (c : B → Option J → Bar p) (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if n ≤ k s then term c (dropAt n s k) else 0

lemma term_at (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) :
    term c k = atom c k s * ∏ u ∈ univ.erase s, atom c k u := by
  rw [mul_prod_erase _ _ (mem_univ _),Fintype.prod_prod_type]
  rfl

lemma termBack_at (c : B → Option J → Bar p) (s : B × Option J)
    (n : ℕ) (k : Digit B J) :
    teichLift p (c s.1 s.2)^n * termBack c s n k =
      (if n ≤ k s then co p (k s - n) else 0) *
        teichLift p (c s.1 s.2)^(k s) * ∏ u ∈ univ.erase s, atom c k u := by
  rw [termBack]
  split
  · rename_i hn
    have he : (∏ u ∈ univ.erase s, atom c (dropAt n s k) u) =
        ∏ u ∈ univ.erase s, atom c k u :=
      prod_congr rfl fun u hu => by simp [atom,dropAt,(mem_erase.mp hu).1]
    rw [term_at c _ s,he,show atom c (dropAt n s k) s =
      co p (k s - n) * teichLift p (c s.1 s.2)^(k s-n) by simp [atom,dropAt]]
    have hq : teichLift p (c s.1 s.2)^(k s) =
        teichLift p (c s.1 s.2)^n * teichLift p (c s.1 s.2)^(k s-n) := by
      rw [← pow_add,Nat.add_sub_of_le hn]
    rw [hq]
    ring
  simp

lemma term_rec (c : B → Option J → Bar p) (s : B × Option J) (k : Digit B J) :
    (k s:ℂ_[p]) * term c k =
      dworkGamma p * teichLift p (c s.1 s.2) * termBack c s 1 k -
      (p:ℂ_[p]) * dworkGamma p * teichLift p (c s.1 s.2)^p * termBack c s p k := by
  have he := termBack_at c s 1 k
  rw [pow_one] at he
  rw [mul_assoc (dworkGamma p),he,mul_assoc ((p:ℂ_[p]) * dworkGamma p),termBack_at]
  rw [term_at c k s,atom,← mul_assoc,← mul_assoc,log_formula]
  split_ifs <;> ring

def sliceBack (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if advances p a x y k then termBack c s n k else 0

lemma sum_back (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) :
    HasSum (sliceBack c a y x s n) (raw c a y (slide n s.1 s.2 x)) := by
  have h : Function.support (sliceBack c a y x s n) ⊆ Set.range (bump n s) := by
    intro k hk
    by_cases hh : n ≤ k s
    · exact ⟨_,bump_drop hh⟩
    exact (hk (by simp [sliceBack,termBack,hh])).elim
  have hz (k) (hk : k ∉ Set.range (bump n s)) : sliceBack c a y x s n k = 0 :=
    Classical.byContradiction fun he => hk (h he)
  apply ((bump_injective n s).hasSum_iff hz).mp
  refine (summable_slice c a y (slide n s.1 s.2 x)).hasSum.congr_fun fun k => ?_
  rcases s with ⟨l,j⟩
  simp only [sliceBack,Function.comp_apply,advances_bump,termBack,drop_bump,slice]
  rw [ite_eq_left (show n ≤ bump n (l,j) k (l,j) by simp [bump])]

def moment (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) : ℂ_[p] :=
  ∑' k : Digit B J, (k s:ℂ_[p]) * slice c a y x k

theorem moment_hasSum (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) :
    HasSum (fun k : Digit B J => (k s:ℂ_[p]) * slice c a y x k)
      (dworkGamma p * teichLift p (c s.1 s.2) * raw c a y (shift s.1 s.2 x) -
        (p:ℂ_[p]) * dworkGamma p * teichLift p (c s.1 s.2)^p *
          raw c a y (slide p s.1 s.2 x)) := by
  refine (((sum_back c a y x s 1).mul_left (dworkGamma p * teichLift p (c s.1 s.2))).sub
    ((sum_back c a y x s p).mul_left ((p:ℂ_[p]) * dworkGamma p *
      teichLift p (c s.1 s.2)^p))).congr_fun fun k => ?_
  simp only [sliceBack,slice]
  split
  · exact term_rec _ _ _
  simp

theorem moment_eq (ha : ∀ v, a v < p) (c : B → Option J → Bar p)
    (y x : Index B J) (l : B) (j : Option J) :
    moment c a y x (l,j) =
      dworkGamma p * teichLift p (c l j) * raw c a y (shift l j x) -
        (p:ℂ_[p]) * dworkGamma p * teichLift p (c l j)^p *
          pull l j (fun z => raw c a z x) y := by
  rw [← raw_carry ha]
  exact (moment_hasSum c a y x (l,j)).tsum_eq

theorem row_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (l : B) :
    (∑ j, moment c a y x (l,j)) =
      ((p:ℂ_[p]) * y.1 l - x.1 l) * raw c a y x := by
  have hm (j) : HasSum (fun k : Digit B J => (k (l,j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,j)) := (moment_hasSum c a y x (l,j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun j _ => hm j) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    have he : ((∑ j, k (l,j)):ℕ) + x.1 l = p*y.1 l := h.1 l
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  simp

theorem col_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (j : J) :
    (∑ l, moment c a y x (l,some j)) =
      ((p:ℂ_[p]) * y.2 j + a j - x.2 j) * raw c a y x := by
  have hm (l) : HasSum (fun k : Digit B J => (k (l,some j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,some j)) := (moment_hasSum c a y x (l,some j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun l _ => hm l) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast h.2 j)
  simp

end Fruit.Raw
end

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : Option J} {k : Digit B J}
variable {c : B → Option J → Bar p} {M : Finset B}

lemma mass_shift (l : B) (j : Option J) (x : Index B J) :
    mass (shift l j x) = mass x + 1 := by
  simp [mass,shift,sum_add_distrib]

lemma deg_shift_le (l : B) (j : Option J) (x : Index B J) :
    degX (shift l j x) ≤ degX x + 1 := by
  cases j <;> simp [degX,shift,sum_add_distrib]

lemma valid.shifted (h : valid t M x) (l : B) (j : Option J) :
    valid t M (shift l j x) := by
  refine ⟨fun i hi => (h.1 i hi).trans_le (Nat.le_add_right _ _),?_⟩
  have he := h.2
  rw [mass_shift]
  have hd := deg_shift_le l j x
  omega

lemma valid.erase (h : valid t M x) (hl : 0 < x.1 l) :
    valid t (M.erase l) x := by
  refine ⟨fun i hi => ?_,h.2⟩
  by_cases he : i=l
  · exact he.symm ▸ hl
  exact h.1 i fun hm => hi (mem_erase.mpr ⟨he,hm⟩)

lemma valid.raised (h : valid (t+1) M x) (j : Option J) : valid t M (raiseX j x) := by
  have he : degX (raiseX j x) ≤ degX x + 1 := by
    cases j <;> simp [degX,raiseX,sum_add_distrib]
  have hd := h.2
  exact ⟨h.1,show degX (raiseX j x) + t ≤ Raw.mass x by omega⟩

def permits (p t : ℕ) (a : J → ℕ) := (p-1)*t ≤ ∑ j, a j

lemma advances.degree (h : advances p a x y k) :
    p * degX y + (∑ j, a j) ≤ (∑ i, ∑ j, k (i,j)) + degX x := by
  rw [degX,mul_sum,← sum_add_distrib]
  simp only [← h.2,sum_add_distrib,degX]
  apply Nat.add_le_add_right
  rw [sum_comm]
  exact sum_le_sum fun i _ => by rw [Fintype.sum_option]; exact Nat.le_add_left _ _

lemma advances.valid (h : advances p a x y k) (ht : permits p t a) (hx : valid t M x) :
    valid t M y := by
  refine ⟨fun l hl => ?_,?_⟩
  · have h₁ := h.1 l
    by_contra! hy
    rw [show y.1 l = 0 by omega,mul_zero] at h₁
    have h₂ := hx.1 l hl
    omega
  have hp := (Fact.out : p.Prime).pos
  apply Nat.le_of_mul_le_mul_left _ hp
  have ht' : p*t ≤ (∑ j, a j) + t := by
    unfold permits at ht
    simpa only [← Nat.succ_mul,show (p-1).succ=p by omega] using Nat.add_le_add_right ht t
  rw [mul_add,← h.mass_eq]
  exact (Nat.add_le_add_left ht' _).trans (by
    rw [← add_assoc]
    refine (Nat.add_le_add_right h.degree _).trans ?_
    rw [add_assoc]
    exact Nat.add_le_add_left hx.2 _)

def core (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ) (y x : Index B J) :=
  normFac p M y x * raw c a y x

def powerUp (c : B → Option J → Bar p) (l : B) (j : Option J) := c l j ^ p

lemma entry_eq (c : B → Option J → Bar p) (ht : permits p t a)
    (hx : valid t M x) (y : Index B J) : entry c t M a y x = core c M a y x := by
  by_cases h : valid t M y
  · exact ite_eq_left ⟨h,hx⟩
  have he : slice c a y x = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.valid ht hx)
  simp [entry,core,h,raw,he]

lemma shift_in (p : ℕ) [Fact p.Prime] (M : Finset B) (x y : Index B J)
    (l : B) (j : Option J) :
    normFac p M y (shift l j x) = normFac p M y x * dworkGamma p := by
  rw [normFac,normFac,mass_shift,pow_succ]
  ring

lemma shift_out (p : ℕ) [Fact p.Prime] (M : Finset B) (x y : Index B J)
    (l : B) (j : Option J) :
    normFac p M (shift l j y) x * dworkGamma p = normFac p M y x := by
  rw [normFac,normFac,mass_shift,pow_succ]
  have he := gamma_ne p
  field_simp

lemma erase_fac (p : ℕ) [Fact p.Prime] (hl : l ∈ M) (x y : Index B J) :
    (p:ℂ_[p]) * normFac p (M.erase l) y x = normFac p M y x := by
  have he := Finset.card_erase_add_one hl
  unfold normFac
  conv_rhs => rw [← he,pow_succ]
  ring

lemma core_erase (c : B → Option J → Bar p) (a : J → ℕ) (hl : l ∈ M) (x y : Index B J) :
    (p:ℂ_[p]) * core c (M.erase l) a y x = core c M a y x := by
  rw [core,core,← mul_assoc,erase_fac p hl]

lemma core_pull (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ)
    (x y : Index B J) (l : B) (j : Option J) :
    pull l j (fun z => core c M a z x) y =
      normFac p M y x * dworkGamma p * pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift,pull_shift,shift_out,core]
  rw [pull_zero _ h,pull_zero _ h,mul_zero]

lemma moment_normal (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (l : B) (j : Option J) :
    normFac p M y x * moment c a y x (l,j) =
      teichLift p (c l j) * core c M a y (shift l j x) -
      (p:ℂ_[p]) * (teichLift p (powerUp c l j) * pull l j (fun z => core c M a z x) y) := by
  rw [moment_eq ha,core_pull,powerUp,teichLift_pow,core,shift_in]
  ring

theorem core_row (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (l : B) :
    (x.1 l:ℂ_[p]) * core c M a y x +
        (∑ j, teichLift p (c l j) * core c M a y (shift l j x)) =
      (p:ℂ_[p]) * ((y.1 l:ℂ_[p]) * core c M a y x +
        ∑ j, teichLift p (powerUp c l j) * pull l j (fun z => core c M a z x) y) := by
  have h := congrArg (fun v => normFac p M y x * v) (row_moment c a y x l)
  simp only [mul_sum,moment_normal ha,sum_sub_distrib] at h
  rw [← mul_sum (a:=(p:ℂ_[p]))] at h
  rw [show core c M a y x = normFac p M y x * raw c a y x from rfl]
  linear_combination h

theorem core_col (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (j : J) :
    (x.2 j:ℂ_[p]) * core c M a y x +
        (∑ l, teichLift p (c l (some j)) * core c M a y (shift l (some j) x)) =
      ((p:ℂ_[p]) * y.2 j + a j) * core c M a y x +
        (p:ℂ_[p]) * ∑ l, teichLift p (powerUp c l (some j)) *
          pull l (some j) (fun z => core c M a z x) y := by
  have h := congrArg (fun v => normFac p M y x * v) (col_moment c a y x j)
  simp only [mul_sum,moment_normal ha,sum_sub_distrib] at h
  rw [← mul_sum (a:=(p:ℂ_[p]))] at h
  rw [show core c M a y x = normFac p M y x * raw c a y x from rfl]
  linear_combination h

theorem entry_row (ha : ∀ v, a v < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hl : l ∈ M) (hx : valid t M x) (y : Index B J) :
    (x.1 l:ℂ_[p]) * entry c t (M.erase l) a y x +
        (∑ j, teichLift p (c l j) * entry c t (M.erase l) a y (shift l j x)) =
      (y.1 l:ℂ_[p]) * entry c t M a y x +
        ∑ j, teichLift p (powerUp c l j) * pull l j (fun z => entry c t M a z x) y := by
  have he : (p:ℂ_[p]) * ((x.1 l:ℂ_[p]) * entry c t (M.erase l) a y x) =
      (x.1 l:ℂ_[p]) * core c M a y x := by
    by_cases h : x.1 l = 0
    · simp [h]
    rw [entry_eq c ht (hx.erase (Nat.pos_of_ne_zero h)),mul_left_comm,core_erase c a hl]
  have hf (j : Option J) : valid t (M.erase l) (shift l j x) :=
    (hx.shifted l j).erase (by simp [shift])
  apply mul_left_cancel₀ (show (p:ℂ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [mul_add,he,mul_sum]
  have hg (j : Option J) :
      (p:ℂ_[p]) * (teichLift p (c l j) * entry c t (M.erase l) a y (shift l j x)) =
        teichLift p (c l j) * core c M a y (shift l j x) := by
    rw [entry_eq c ht (hf j),mul_left_comm,core_erase c a hl]
  simp only [hg,entry_eq c ht hx]
  exact core_row ha _ _ _ _ _

theorem entry_col (ha : ∀ v, a v < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hx : valid t M x) (y : Index B J) (j : J) :
    (x.2 j:ℂ_[p]) * entry c t M a y x +
        (∑ l, teichLift p (c l (some j)) * entry c t M a y (shift l (some j) x)) =
      ((p:ℂ_[p]) * y.2 j + a j) * entry c t M a y x +
        (p:ℂ_[p]) * ∑ l, teichLift p (powerUp c l (some j)) *
          pull l (some j) (fun z => entry c t M a z x) y := by
  simp only [entry_eq c ht hx,entry_eq c ht (hx.shifted _ _)]
  exact core_col ha _ _ _ _ _

end Fruit.Raw
end

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : J} {k : Digit B J}
variable {c : B → Option J → Bar p} {M : Finset B}

def up (a : J → ℕ) (j : J) := fun i => a i + if i = j then 1 else 0

def reset (a : J → ℕ) (j : J) := fun i => if i = j then 0 else a i

lemma raise_none (x : Index B J) : raiseX none x = x := by
  simp [raiseX]

lemma raise_injective (j : Option J) : Function.Injective (raiseX j : Index B J → Index B J) := by
  intro x y h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    exact he
  funext i
  exact Nat.add_right_cancel (congrArg (fun z => z.2 i) h :
    x.2 i + (if some i=j then 1 else 0) = y.2 i + (if some i=j then 1 else 0))

lemma permits.up (h : permits p t a) (j : J) : permits p t (Raw.up a j) :=
  h.trans (sum_le_sum fun _ _ => Nat.le_add_right _ _)

lemma permits.lower (h : permits p (t+1) a) : permits p t a :=
  (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h

lemma permits.reset (h : permits p (t+1) a) (hj : a j = p-1) : permits p t (Raw.reset a j) := by
  have he : ∑ i, a i = (∑ i, Raw.reset a j i) + (p-1) := by
    rw [← add_sum_erase _ a (mem_univ j),hj,
      ← add_sum_erase _ (Raw.reset a j) (mem_univ j),add_comm (p-1)]
    have hg : Raw.reset a j j = 0 := by simp [Raw.reset]
    rw [hg,zero_add]
    exact congrArg (fun n => n + (p-1)) <|
      sum_congr rfl fun i hi => by simp [Raw.reset,(mem_erase.mp hi).1]
  unfold permits at h
  rw [he,Nat.mul_succ] at h
  exact Nat.le_of_add_le_add_right h

lemma advances_up (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J) (j : J) :
    advances p (up a j) (raiseX (some j) x) y k ↔ advances p a x y k := by
  simp only [advances,up,raiseX,Option.some.injEq,← add_assoc,add_left_inj]

lemma advances_reset (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (j : J) (hj : a j = p-1) (hp : 0 < p) :
    advances p (reset a j) (raiseX (some j) x) (raiseX (some j) y) k ↔ advances p a x y k := by
  unfold advances
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  by_cases h : i=j
  · simp only [h,raiseX,Option.some.injEq,reset,mul_add,ite_true,mul_one,hj]
    omega
  simp [raiseX,reset,h]

lemma advances.raise_range {p : ℕ} {a : J → ℕ}
    (h : advances p (reset a j) (raiseX (some j) x) y k) :
    ∃ z, raiseX (some j) z = y := by
  have ht : 0 < y.2 j := by
    by_contra! hz
    have he := h.2 j
    simp [raiseX,reset,show y.2 j=0 by omega] at he
  refine ⟨(y.1,fun i => y.2 i - if i=j then 1 else 0),Prod.ext rfl ?_⟩
  funext i
  by_cases hi : i=j
  · simp [raiseX,hi,Nat.sub_add_cancel ht]
  simp [raiseX,hi]

theorem no_carry (ht : permits p t a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (j : J) (y : Index B J) :
    entry c t M (up a j) y (raiseX (some j) x) =
      entry c t M a y (raiseX none x) := by
  rw [entry_eq c (ht.up j) (hx.raised _),entry_eq c ht (hx.raised _),raise_none]
  simp only [core,normFac,mass,raw,slice,advances_up]
  rfl

theorem carry_zero (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (y : Index B J) :
    entry c t M a y (raiseX none x) = entry c (t+1) M a y x := by
  rw [entry_eq c ht.lower (hx.raised _),entry_eq c ht hx,raise_none]

theorem carry_hit (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (hj : a j = p-1) (y : Index B J) :
    entry c t M (reset a j) (raiseX (some j) y) (raiseX (some j) x) =
      entry c (t+1) M a y x := by
  rw [entry_eq c (ht.reset hj) (hx.raised _),entry_eq c ht hx]
  have hp := (Fact.out : p.Prime).pos
  simp only [core,normFac,mass,raw,slice,advances_reset p a _ _ _ _ hj hp]
  rfl

theorem carry_miss (c : B → Option J → Bar p)
    (hy : ¬ ∃ z, raiseX (some j) z = y) (a : J → ℕ)
    (t : ℕ) (M : Finset B) (x : Index B J) :
    entry c t M (reset a j) y (raiseX (some j) x) = 0 := by
  have h : slice c (reset a j) y (raiseX (some j) x) = 0 := by
    funext k
    exact ite_eq_right fun hk => hy hk.raise_range
  simp [entry,raw,h]

section CLM

variable {I K : Type}

abbrev basis (p : ℕ) [Fact p.Prime] (i : I) : Space p I := pt _ i

abbrev Op (p : ℕ) [Fact p.Prime] (I : Type) := Space p I →L[ℂ_[p]] Space p I

def along (p : ℕ) [Fact p.Prime] (f : I → K) : Space p I →L[ℂ_[p]] Space p K :=
  WeightedC0.mkCLM (fun i => basis p (f i)) 1 zero_le_one
    (fun i => by simp only [basis,pt_norm,PosReal.one_val,mul_one,le_refl])

lemma along_basis (p : ℕ) [Fact p.Prime] (f : I → K) (i : I) :
    along p f (basis p i) = basis p (f i) :=
  mk_points _ _ _ _

lemma along_coord {f : I → K} (hf : Function.Injective f) (v : Space p I) (i : I) :
    along p f v (f i) = v i := by
  have h : (WeightedC0.coordCLM (f i)).comp (along p f) = WeightedC0.coordCLM i := by
    apply eq_points
    intro j
    change along p f (basis p j) (f i) = basis p j i
    rw [along_basis,basis,basis,pt_apply,pt_apply,hf.eq_iff]
  exact DFunLike.congr_fun h v

lemma along_miss (f : I → K) {i : K} (hi : ¬ ∃ j, f j = i) (v : Space p I) :
    along p f v i = 0 := by
  have h : (WeightedC0.coordCLM i).comp (along p f) = 0 := by
    apply eq_points
    intro j
    change along p f (basis p j) i = 0
    rw [along_basis,basis,pt_apply,ite_eq_right (fun he => hi ⟨j,he.symm⟩)]
  exact DFunLike.congr_fun h v

def diagonal (p : ℕ) [Fact p.Prime] (f : I → ℕ) : Op p I :=
  WeightedC0.diagCLM (fun x => (f x:ℂ_[p])) 1 zero_le_one
    (fun x => norm_natCast_padicComplex_le_one p (f x))

lemma diagonal_basis (p : ℕ) [Fact p.Prime] (f : I → ℕ) (i : I) :
    diagonal p f (basis p i) = (f i:ℂ_[p]) • basis p i := by
  apply WeightedC0.ext
  intro j
  change (f j:ℂ_[p]) * basis p i j = (f i:ℂ_[p]) * basis p i j
  rw [basis,pt_apply]
  split
  · subst j; rfl
  simp

def restrictOp (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) : Op p (Index B J) :=
  WeightedC0.diagCLM (fun x => if valid t M x then 1 else 0) 1 zero_le_one
    (fun _ => by split <;> simp)

lemma restricted (t : ℕ) (M : Finset B) (v : Space p (Index B J)) (h : lives t M v) :
    restrictOp p t M v = v := by
  apply WeightedC0.ext
  intro i
  change (if valid t M i then (1:ℂ_[p]) else 0) * v i = v i
  split
  · rw [one_mul]
  rw [zero_mul,h i ‹_›]

lemma on_lives {U V : Space p (Index B J) →L[ℂ_[p]] Space p K}
    (h : ∀ i, valid t M i → U (basis p i) = V (basis p i))
    (v : Space p (Index B J)) (hv : lives t M v) : U v = V v := by
  have he : U.comp (restrictOp p t M) = V.comp (restrictOp p t M) := by
    apply eq_points
    intro i
    have hi : restrictOp p t M (basis p i) =
        (if valid t M i then (1:ℂ_[p]) else 0) • basis p i := by
      apply WeightedC0.ext
      intro j
      change (if valid t M j then (1:ℂ_[p]) else 0) * basis p i j =
        (if valid t M i then (1:ℂ_[p]) else 0) * basis p i j
      rw [basis,pt_apply]
      by_cases hj : j=i <;> simp [hj]
    change U (restrictOp p t M (basis p i)) = V (restrictOp p t M (basis p i))
    rw [hi]
    split
    · rw [one_smul,h i ‹_›]
    simp
  simpa only [ContinuousLinearMap.comp_apply,restricted t M v hv] using DFunLike.congr_fun he v

end CLM

end Fruit.Raw
end

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : J}
variable {c : B → Option J → Bar p} {M : Finset B}

def operator (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) := (transfer hp c t M a).choose

lemma nuclear (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : IsNuclear (operator hp c t M a) :=
  (transfer hp c t M a).choose_spec.1

lemma norm_operator (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : ‖operator hp c t M a‖ ≤ 1 :=
  (transfer hp c t M a).choose_spec.2.1

lemma matrix (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (y x : Index B J) :
    matrixEntry (operator hp c t M a) y x = entry c t M a y x :=
  (transfer hp c t M a).choose_spec.2.2 y x

lemma op_basis (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (x y : Index B J) :
    operator hp c t M a (basis p x) y = entry c t M a y x := matrix _ _ _ _ _ _ _

lemma op_bounds (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) (y : Index B J) :
    ‖operator hp c t M a v y‖ ≤ bound p t M y * ‖v‖ := by
  have h : rowSup (operator hp c t M a) y ≤ bound p t M y := by
    apply (rowSup_le_iff (bound_nonneg _ _ _ _)).mpr
    intro x
    simpa only [PosReal.one_val,div_one,mul_one,matrix] using bound_entry hp c t M a y x
  have he := norm_apply_coord_mul_le_rowSup (operator hp c t M a) v y
  simp only [PosReal.one_val,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma op_lives (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) : lives t M (operator hp c t M a v) := by
  intro y hy
  have he := op_bounds hp c t M a v y
  simpa [bound,hy] using he

lemma move_coord (l : B) (j : Option J) (v : Space p (Index B J)) (y : Index B J) :
    along p (shift l j) v y = pull l j v y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift,along_coord (shift_injective _ _)]
  rw [pull_zero _ h,along_miss _ h]

def Dy (c : B → Option J → Bar p) (l : B) : Op p (Index B J) :=
  diagonal p (fun x => x.1 l) +
    ∑ j, teichLift p (c l j) • along p (shift l j)

def Dx (c : B → Option J → Bar p) (j : J) : Op p (Index B J) :=
  diagonal p (fun x => x.2 j) +
    ∑ l, teichLift p (c l (some j)) • along p (shift l (some j))

lemma dy_pt (c : B → Option J → Bar p) (l : B) (x : Index B J) :
    Dy c l (basis p x) = (x.1 l:ℂ_[p]) • basis p x +
      ∑ j, teichLift p (c l j) • basis p (shift l j x) := by
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,diagonal_basis,along_basis]

lemma dx_pt (c : B → Option J → Bar p) (j : J) (x : Index B J) :
    Dx c j (basis p x) = (x.2 j:ℂ_[p]) • basis p x +
      ∑ l, teichLift p (c l (some j)) • basis p (shift l (some j) x) := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,diagonal_basis,along_basis]

lemma dy_eval (c : B → Option J → Bar p) (l : B) (v : Space p (Index B J)) (y : Index B J) :
    Dy c l v y = (y.1 l:ℂ_[p]) * v y +
      ∑ j, teichLift p (c l j) * pull l j v y := by
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,WeightedC0.add_apply,WeightedC0.sum_apply,
    WeightedC0.smul_apply,move_coord]
  rfl

lemma dx_eval (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (y : Index B J) :
    Dx c j v y = (y.2 j:ℂ_[p]) * v y +
      ∑ l, teichLift p (c l (some j)) * pull l (some j) v y := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,WeightedC0.add_apply,WeightedC0.sum_apply,
    WeightedC0.smul_apply,move_coord]
  rfl

theorem chain_Y (hp : 5 ≤ p) (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hl : l ∈ M) (v : Space p (Index B J)) (hv : lives t M v) :
    operator hp c t (M.erase l) a (Dy c l v) = Dy (powerUp c) l (operator hp c t M a v) := by
  refine on_lives (U:=(operator hp c t (M.erase l) a).comp (Dy c l))
    (V:=(Dy (powerUp c) l).comp (operator hp c t M a)) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have hh : ⇑(operator hp c t M a (basis p x)) = fun z => entry c t M a z x :=
    funext (op_basis _ _ _ _ _ x)
  simp only [ContinuousLinearMap.comp_apply,dy_pt,map_add,map_smul,map_sum,
    WeightedC0.add_apply,WeightedC0.sum_apply,WeightedC0.smul_apply,dy_eval,hh,op_basis]
  exact entry_row ha ht c hl hx y

theorem chain_X (hp : 5 ≤ p) (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives t M v) :
    operator hp c t M a (Dx c j v) =
      (p:ℂ_[p]) • Dx (powerUp c) j (operator hp c t M a v) +
        (a j:ℂ_[p]) • operator hp c t M a v := by
  refine on_lives (U:=(operator hp c t M a).comp (Dx c j))
    (V:=(p:ℂ_[p]) • (Dx (powerUp c) j).comp (operator hp c t M a) +
        (a j:ℂ_[p]) • operator hp c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have hh : ⇑(operator hp c t M a (basis p x)) = fun z => entry c t M a z x :=
    funext (op_basis _ _ _ _ _ x)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,dx_pt,map_add,map_smul,map_sum,WeightedC0.add_apply,
    WeightedC0.sum_apply,WeightedC0.smul_apply,dx_eval,hh,op_basis]
  rw [entry_col ha ht c hx y j]
  ring

theorem chain_up (hp : 5 ≤ p) (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M (up a j) (along p (raiseX (some j)) v) = operator hp c t M a v := by
  refine on_lives (U:=(operator hp c t M (up a j)).comp (along p (raiseX (some j))))
    (V:=operator hp c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,along_basis,op_basis,op_basis]
  simpa only [raise_none] using no_carry ht c hx j y

theorem chain_zero (hp : 5 ≤ p) (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M a v = operator hp c (t+1) M a v := by
  refine on_lives (U:=operator hp c t M a) (V:=operator hp c (t+1) M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [op_basis,op_basis]
  simpa only [raise_none] using carry_zero ht c hx y

set_option maxHeartbeats 1200000 in
theorem chain_hit (hp : 5 ≤ p) (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (hj : a j = p-1)
    (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M (reset a j) (along p (raiseX (some j)) v) =
      along p (raiseX (some j)) (operator hp c (t+1) M a v) := by
  let E : Op p (Index B J) := along p (raiseX (some j))
  let F := operator hp c t M (reset a j)
  let G := operator hp c (t+1) M a
  have he (x : Index B J) (hx : valid (t+1) M x) :
      (F.comp E) (basis p x) = (E.comp G) (basis p x) := by
    apply WeightedC0.ext
    intro y
    simp only [F,E,G,ContinuousLinearMap.comp_apply,along_basis,op_basis]
    by_cases h : ∃ z, raiseX (some j) z = y
    · obtain ⟨z,rfl⟩ := h
      rw [along_coord (raise_injective _),op_basis,carry_hit ht c hx hj]
    rw [along_miss _ h,carry_miss _ h]
  have hh := on_lives (U:=F.comp E) (V:=E.comp G) he v hv
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hh
  exact hh

end Fruit.Raw
end
end

/- RawOrbit -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

abbrev Family (p : ℕ) [Fact p.Prime] (B J : Type) := Finset B → Op p (Index B J)

variable {p b t n : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {c c' c'' : B → Option J → Bar p} {M : Finset B} {a a' : J → ℕ}
variable {U V : Family p B J} {π τ : Perm J} {Q Q' : ℕ}

structure Branch (c c' : B → Option J → Bar p) (t : ℕ) (π : Perm J)
    (Q : ℕ) (a : J → ℕ) (U : Family p B J) : Prop where
  norm : ∀ M, ‖U M‖ ≤ 1
  stable : ∀ M v, lives t M v → lives t M (U M v)
  y : ∀ M i, i ∈ M → ∀ v, lives t M v →
    U (M.erase i) (Dy c i v) = Dy c' i (U M v)
  x : ∀ M j v, lives t M v →
    U M (Dx c j v) = (Q:ℂ_[p]) • Dx c' (π j) (U M v) + (a j:ℂ_[p]) • U M v

structure Active (t : ℕ) (U : Family p B J) : Prop where
  nuclear : ∀ M, IsNuclear (U M)
  range : ∀ M v, lives t M (U M v)
  input : ∀ M x, ¬valid t M x → U M (basis p x) = 0

lemma Branch.comp (h₁ : Branch c c' t π Q a U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Branch c c'' t (τ * π) (Q * Q') (fun j => a j + Q * a' (π j))
      (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => ?_,fun M v hv => h₂.stable _ _ (h₁.stable _ _ hv),?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (h₂.norm _) (norm_nonneg _) (h₁.norm _))
  · intro M i hi v hv
    simp only [ContinuousLinearMap.comp_apply,h₁.y M i hi v hv,h₂.y M i hi _ (h₁.stable M v hv)]
  intro M j v hv
  simp only [ContinuousLinearMap.comp_apply,h₁.x M j v hv,map_add,map_smul,
    h₂.x M (π j) _ (h₁.stable M v hv),Perm.mul_apply,Nat.cast_mul,Nat.cast_add]
  module

lemma Active.then_branch (h₁ : Active t U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Active t (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => (h₁.nuclear M).comp_left _,fun M v => h₂.stable _ _ (h₁.range _ _),?_⟩
  intro M x hx
  simp only [ContinuousLinearMap.comp_apply,h₁.input _ _ hx,map_zero]

lemma step_branch (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c (powerUp c) t 1 p a (fun M => operator hp c t M a) :=
  ⟨fun _ => norm_operator _ _ _ _ _,fun _ _ _ => op_lives _ _ _ _ _ _,
    fun _ _ hi _ hv => chain_Y hp ha ht c hi _ hv,
    fun _ j _ hv => chain_X hp ha ht c j _ hv⟩

lemma step_active (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Active t (fun M => operator hp c t M a) := by
  refine ⟨fun M => nuclear hp c t M a,fun M => op_lives hp c t M a,?_⟩
  intro M x hx
  apply WeightedC0.ext
  intro y
  simp only [op_basis,entry,hx,and_false,ite_false,WeightedC0.zero_apply]

def roll (π : Perm J) : Perm (Index B J) where
  toFun x := (x.1, fun j => x.2 (π j))
  invFun x := (x.1, fun j => x.2 (π.symm j))
  left_inv x := by simp
  right_inv x := by simp

lemma roll_valid (π : Perm J) (x : Index B J) :
    valid t M (roll π x) ↔ valid t M x := by
  have hd : degX (roll π x) = degX x := Equiv.sum_comp π x.2
  rw [valid,valid,hd]
  rfl

lemma roll_shift (π : Perm J) (i : B) (j : Option J) (x : Index B J) :
    (roll π).symm (shift i j x) = shift i (Option.map π j) ((roll π).symm x) := by
  refine Prod.ext rfl ?_
  funext k
  cases j with
  | none => simp [roll,shift]
  | some j =>
    change x.2 (π.symm k) + (if some (π.symm k)=some j then 1 else 0) =
      x.2 (π.symm k) + (if some k=some (π j) then 1 else 0)
    simp only [Option.some.injEq,π.symm_apply_eq]

lemma roll_raise (π : Perm J) (j : Option J) (x : Index B J) :
    (roll π).symm (raiseX j x) = raiseX (Option.map π j) ((roll π).symm x) := by
  refine Prod.ext rfl ?_
  funext k
  cases j with
  | none => simp [roll,raiseX]
  | some j =>
    change x.2 (π.symm k) + (if some (π.symm k)=some j then 1 else 0) =
      x.2 (π.symm k) + (if some k=some (π j) then 1 else 0)
    simp only [Option.some.injEq,π.symm_apply_eq]

abbrev close (p : ℕ) [Fact p.Prime] (π : Perm J) : Op p (Index B J) :=
  Word.relabel p (roll π)

lemma close_basis (p : ℕ) [Fact p.Prime] (π : Perm J) (x : Index B J) :
    close p π (basis p x) = basis p ((roll π).symm x) := by
  rw [close,Word.relabel,basis,mk_points]
  rfl

lemma close_val (π : Perm J) (x : Index B J) (v : Space p (Index B J)) :
    close p π v x = v (roll π x) := by
  have h : (WeightedC0.coordCLM x).comp (close p π) = WeightedC0.coordCLM (roll π x) := by
    apply eq_points
    intro y
    change close p π (basis p y) x = basis p y (roll π x)
    rw [close_basis,basis,basis,pt_apply,pt_apply]
    simp only [← Equiv.apply_eq_iff_eq_symm_apply]
  exact DFunLike.congr_fun h v

def Twist (π : Perm J) (c c' : B → Option J → Bar p) :=
  ∀ i j, c' i (Option.map π j) = c i j

lemma close_Y (h : Twist π c c') (i : B) (v : Space p (Index B J)) :
    close p π (Dy c i v) = Dy c' i (close p π v) := by
  have he : (close p π).comp (Dy c i) = (Dy c' i).comp (close p π) := by
    apply eq_points
    intro x
    change close p π (Dy c i (basis p x)) = Dy c' i (close p π (basis p x))
    rw [dy_pt,close_basis,dy_pt,map_add,map_smul,close_basis,map_sum]
    congr 1
    let e := Equiv.optionCongr π
    rw [← Equiv.sum_comp e (fun j =>
      teichLift p (c' i j) • basis p (shift i j ((roll π).symm x)))]
    apply sum_congr rfl
    intro j _
    have hj : e j = Option.map π j := by cases j <;> rfl
    rw [map_smul,close_basis,roll_shift,hj,h]
  exact DFunLike.congr_fun he v

lemma close_X (h : Twist π c c') (j : J) (v : Space p (Index B J)) :
    close p π (Dx c j v) = Dx c' (π j) (close p π v) := by
  have he : (close p π).comp (Dx c j) = (Dx c' (π j)).comp (close p π) := by
    apply eq_points
    intro x
    change close p π (Dx c j (basis p x)) = Dx c' (π j) (close p π (basis p x))
    have hj : ((roll π).symm x).2 (π j) = x.2 j := by
      change x.2 (π.symm (π j)) = _
      rw [symm_apply_apply]
    rw [dx_pt,close_basis,dx_pt,map_add,map_smul,close_basis,map_sum,hj]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hc : c' i (some (π j)) = c i (some j) := h i (some j)
    rw [map_smul,close_basis,roll_shift,Option.map_some,hc]
  exact DFunLike.congr_fun he v

theorem close_branch (h : Twist π c c') (t : ℕ) :
    Branch c c' t π 1 (fun _ => 0) (fun _ => close p π) := by
  refine ⟨fun _ => WeightedC0.norm_mkCLM_le _ _ _ _,?_,?_,?_⟩
  · intro M v hv x hx
    rw [close_val]
    exact hv _ (mt (roll_valid π x).mp hx)
  · exact fun M i _ v _ => close_Y h i v
  intro M j v _
  rw [close_X h,Nat.cast_one,Nat.cast_zero,one_smul,zero_smul,add_zero]

def evolve (c : B → Option J → Bar p) (n : ℕ) := fun i j => c i j ^ p^n

lemma evolve_succ (c : B → Option J → Bar p) (n : ℕ) :
    powerUp (evolve c n) = evolve c (n+1) := by
  funext i j
  rw [evolve,powerUp,evolve,pow_succ,← pow_mul]

def walk (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    Family p B J :=
  fun M => Word.compose (fun k => operator hp (evolve c k) t M (f k)) n

lemma walk_succ (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    walk hp c t f (n+1) = fun M =>
      (operator hp (evolve c n) t M (f n)).comp (walk hp c t f n M) := rfl

theorem walk_branch (hp : 5 ≤ p) (c : B → Option J → Bar p)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c (evolve c n) t 1 (p^n) (Word.carrySum p n f) (walk hp c t f n) := by
  induction n with
  | zero =>
    have he : evolve c 0 = c := by funext i j; simp [evolve]
    rw [he]
    refine ⟨fun M => ContinuousLinearMap.norm_id_le,fun _ _ hv => hv,
      fun _ _ _ _ _ => rfl,?_⟩
    intro M j v _
    simp [Word.carrySum,walk,Word.compose]
  | succ n ih =>
    have h := (ih (fun k hk => hf k (by omega))).comp
      (step_branch hp (evolve c n) (hf n (Nat.lt_succ_self n)).1 (hf n (Nat.lt_succ_self n)).2)
    rw [evolve_succ,one_mul,← pow_succ] at h
    rw [Word.carrySum_succ,walk_succ]
    exact h

lemma walk_active (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) : Active t (walk hp c t f n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk_succ]
    refine ⟨fun M => (nuclear _ _ _ _ _).comp_right _,fun M v => op_lives _ _ _ _ _ _,?_⟩
    intro M x hx
    have hh (r : ℕ) : walk hp c t f (r+1) M (basis p x) = 0 := by
      induction r with
      | zero =>
        rw [walk_succ,ContinuousLinearMap.comp_apply]
        exact (step_active hp (evolve c 0) t (f 0)).input M x hx
      | succ r ih =>
        rw [walk_succ,ContinuousLinearMap.comp_apply,ih,map_zero]
    exact hh n

def cycle (hp : 5 ≤ p) (π : Perm J) (c : B → Option J → Bar p) (t : ℕ)
    (f : ℕ → J → ℕ) (n : ℕ) : Family p B J :=
  fun M => (close p π).comp (walk hp c t f n M)

theorem cycle_branch (hp : 5 ≤ p) (h : Twist π (evolve c n) c)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c c t π (p^n) (Word.carrySum p n f) (cycle hp π c t f n) := by
  have hh := (walk_branch hp c hf).comp (close_branch h t)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero] at hh
  exact hh

theorem cycle_active (hp : 5 ≤ p) (h : Twist π (evolve c n) c)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle hp π c t f n) :=
  (walk_active hp c f t hn).then_branch (close_branch h t)

end Fruit.Raw
end
end

/- RawCyclic -/
section
open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Digits
open Word

variable {p b n m q Q : ℕ} {J : Type} {I : Finset J}

def merge (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) : Fin (q * Q) :=
  ⟨(a j).val + q * (d (π j)).val, by
    have he := Nat.mul_le_mul_left q (d (π j)).isLt
    rw [Nat.mul_succ] at he
    have hh := (a j).isLt
    omega⟩

lemma low (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val % q = (a j).val := by
  rw [merge,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a j).isLt]

lemma high (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val / q = (d (π j)).val := by
  rw [merge,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (a j).isLt),
    Nat.div_eq_of_lt (a j).isLt,zero_add]

def append (p : ℕ) (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    J → Fin (p^(n+m)) :=
  fun j => Fin.cast (pow_add p n m).symm (merge π a d j)

variable [Fact p.Prime]

def split (p n m : ℕ) [Fact p.Prime] (π : Perm J) :
    ((J → Fin (p^n)) × (J → Fin (p^m))) ≃ (J → Fin (p^(n+m))) where
  toFun u := append p π u.1 u.2
  invFun z := (fun j => ⟨(z j).val % p^n,Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩,
    fun j => ⟨(z (π.symm j)).val / p^n,by
      apply (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos _)).mpr
      rw [Nat.mul_comm,← pow_add]
      exact (z _).isLt⟩)
  left_inv u := by
    apply Prod.ext
    · exact funext fun j => Fin.ext (low π _ _ j)
    refine funext fun j => Fin.ext ?_
    exact (high π u.1 u.2 (π.symm j)).trans (by rw [apply_symm_apply])
  right_inv z := by
    funext j
    apply Fin.ext
    simp only [append,merge,Fin.val_cast,symm_apply_apply,Nat.mod_add_div]

lemma first_digit (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) {i : ℕ}
    (hi : i < n) : digit p (append p π a d) i = digit p a i := by
  funext j
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ]
  have h : (append p π a d j).val % p^n = (a j).val := low π _ _ _
  rw [← h,Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi)]

lemma last_digit (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) (i : ℕ) (j : J) :
    digit p (append p π a d) (n+i) j = digit p d i (π j) := by
  have h : (append p π a d j).val / p^n = (d (π j)).val := high π _ _ _
  rw [digit,digit,pow_add p n i,← Nat.div_div_eq_div_mul,h]

lemma maximal (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val = q * Q - 1 ↔
    (a j).val = q - 1 ∧ (d (π j)).val = Q - 1 := by
  have hq := Nat.zero_lt_of_lt (a j).isLt
  have hQ := Nat.zero_lt_of_lt (d (π j)).isLt
  have hh : q*Q-1 = q-1 + q*(Q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have h := Nat.le_mul_of_pos_right q hQ
    omega
  rw [hh]
  constructor
  · intro h
    have hl := low π a d j
    have hr := high π a d j
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hl
    rw [h,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (by omega),zero_add] at hr
    exact ⟨hl.symm,hr.symm⟩
  rintro ⟨h₁,h₂⟩
  simp only [merge,h₁,h₂]

def send (π : Perm J) (I : Finset J) := I.map π.toEmbedding

lemma mem_send (π : Perm J) (I : Finset J) (j : J) : π j ∈ send π I ↔ j ∈ I := by
  simp [send]

lemma send_card (π : Perm J) (I : Finset J) : (send π I).card = I.card := card_map _

lemma send_mul (π τ : Perm J) (I : Finset J) : send (τ*π) I = send τ (send π I) := by
  rw [send,send,send,map_map]
  rfl

lemma send_fixed (π : Perm J) (I : Finset J) :
    send π I = I ↔ ∀ j, π j ∈ I ↔ j ∈ I := by
  constructor
  · intro h j
    simpa only [h] using mem_send π I j
  intro h
  ext j
  obtain ⟨u,rfl⟩ := π.surjective j
  exact (mem_send π I u).trans (h u).symm

lemma layer_append (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    Layer (p^(n+m)) I (Grid.digits (append p π a d)) ↔
      Layer (p^n) I (Grid.digits a) ∧ Layer (p^m) (send π I) (Grid.digits d) := by
  have he (j) : Grid.digits (append p π a d) j = p^(n+m)-1 ↔
      Grid.digits a j = p^n-1 ∧ Grid.digits d (π j) = p^m-1 := by
    have hx : Grid.digits (append p π a d) j = (merge π a d j).val := rfl
    rw [hx,pow_add]
    exact maximal π a d j
  constructor
  · intro h
    refine ⟨fun j hj => ((he j).mp (h j hj)).1,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ((he i).mp (h i ((mem_send π I i).mp hj))).2
  rintro ⟨ha,hd⟩ j hj
  exact (he _).mpr ⟨ha j hj,hd _ ((mem_send π I j).mpr hj)⟩

lemma max_div (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (x*y-1)/x = y-1 ∧ (x*y-1) % x = x-1 := by
  have hh : x*y-1 = x-1 + x*(y-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have h := Nat.le_mul_of_pos_right x hy
    omega
  rw [hh,Nat.add_mul_div_left _ _ hx,Nat.div_eq_of_lt (by omega),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl⟩

lemma max_digit {i : ℕ} (hi : i < b) {z : J → Fin (p^b)} {j : J}
    (h : (z j).val = p^b-1) : digit p z i j = p-1 := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ b from hi)
  rw [digit,h,hk,Nat.add_assoc,pow_add,(max_div _ _ (pow_pos hp _) (pow_pos hp _)).1,
    pow_add,pow_one]
  exact (max_div _ _ hp (pow_pos hp _)).2

lemma read_digit [Fintype J] {z : J → Fin (p^b)}
    (h : Layer (p^b) I (Grid.digits z)) (i : ℕ) (hi : i < b) :
    (∀ j, digit p z i j < p) ∧ Raw.permits p I.card (digit p z i) := by
  refine ⟨fun _ => Nat.mod_lt _ (Fact.out : p.Prime).pos,?_⟩
  calc (p-1) * I.card = ∑ _ ∈ I, (p-1) := by rw [sum_const,smul_eq_mul,mul_comm]
       _ = ∑ j ∈ I, digit p z i j := sum_congr rfl fun j hj =>
         (max_digit hi (show (z j).val = _ from h j hj)).symm
       _ ≤ ∑ j, digit p z i j := sum_le_sum_of_subset (subset_univ _)

lemma beta (π : Perm J) [Fintype J] [DecidableEq J] (a : J → Fin (p^n)) (d : J → Fin (p^m))
    (β : J → ℂ_[p]) (ht : ∀ j, β (π j) = β j ^ p^n) :
    (∏ j ∈ Iᶜ, β j ^ Grid.digits (append p π a d) j) =
       (∏ j ∈ Iᶜ, β j ^ Grid.digits a j) *
       (∏ j ∈ (send π I)ᶜ, β j ^ Grid.digits d j) := by
  have he : (send π I)ᶜ = send π Iᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_compl,mem_send,mem_send,mem_compl]
  rw [he,send,prod_map,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change β j ^ ((a j).val + p^n * (d (π j)).val) =
      β j ^ (a j).val * β (π j) ^ (d (π j)).val
  rw [ht,pow_add,pow_mul]

end Fruit.Digits
end

open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {π τ : Perm J} {c c' c'' : B → Option J → Bar p} {a a' : J → ℕ}

def repDigit (π : Perm J) : Perm (Digit B J) where
  toFun k u := k (u.1,Option.map π.symm u.2)
  invFun k u := k (u.1,Option.map π u.2)
  left_inv k := by funext u; rcases u with ⟨i,_|j⟩ <;> simp
  right_inv k := by funext u; rcases u with ⟨i,_|j⟩ <;> simp

lemma rep_val (π : Perm J) (k : Digit B J) (i : B) (j : Option J) :
    repDigit π k (i,optionCongr π j) = k (i,j) := by
  cases j with
  | none => rfl
  | some j =>
    change k (i,some (π.symm (π j))) = _
    rw [symm_apply_apply]

lemma term_rep (h : Twist π c c') (k : Digit B J) :
    term c' (repDigit π k) = term c k := by
  unfold term
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (optionCongr π) (fun j =>
    LinearTheta.co p (repDigit π k (i,j)) * teichLift p (c' i j) ^ repDigit π k (i,j))]
  apply prod_congr rfl
  intro j _
  rw [rep_val,show optionCongr π j = Option.map π j by cases j <;> rfl,h]

lemma advances_rep {P : ℕ} (ha : ∀ j, a' (π j) = a j) (k : Digit B J) (x y : Index B J) :
    advances P a' ((roll π).symm x) ((roll π).symm y) (repDigit π k) ↔ advances P a x y k := by
  have hr (i : B) : (∑ j, repDigit π k (i,j)) = ∑ j, k (i,j) := by
    rw [← Equiv.sum_comp (optionCongr π) (fun j => repDigit π k (i,j))]
    exact sum_congr rfl fun j _ => rep_val π k i j
  have hc (j : J) : (∑ i, repDigit π k (i,some (π j))) = ∑ i, k (i,some j) :=
    sum_congr rfl fun i _ => rep_val π k i (some j)
  have he (z : Index B J) (j : J) : ((roll π).symm z).2 (π j) = z.2 j := by
    change z.2 (π.symm (π j)) = _
    rw [symm_apply_apply]
  simp only [advances,hr]
  apply and_congr Iff.rfl
  refine ⟨fun h j => ?_,fun h j => ?_⟩
  · simpa only [hc,he,ha] using h (π j)
  obtain ⟨l,rfl⟩ := π.surjective j
  rw [hc,he,he,ha]
  exact h l

lemma raw_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (x y : Index B J) :
    raw c' a' ((roll π).symm y) ((roll π).symm x) = raw c a y x := by
  unfold raw
  rw [← (repDigit π).tsum_eq (slice c' a' ((roll π).symm y) ((roll π).symm x))]
  apply tsum_congr
  intro k
  simp only [slice,advances_rep ha,term_rep h]

lemma entry_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (t : ℕ)
    (M : Finset B) (x y : Index B J) :
    entry c' t M a' ((roll π).symm y) ((roll π).symm x) = entry c t M a y x := by
  have hv (z : Index B J) : valid t M ((roll π).symm z) ↔ valid t M z := roll_valid π.symm z
  rw [entry,entry,hv,hv,raw_rep h ha]
  rfl

theorem close_operator (hp : 5 ≤ p) (h : Twist π c c') (ha : ∀ j, a' (π j) = a j)
    (t : ℕ) (M : Finset B) (v : Space p (Index B J)) :
    close p π (operator hp c t M a v) = operator hp c' t M a' (close p π v) := by
  have he : (close p π).comp (operator hp c t M a) =
      (operator hp c' t M a').comp (close p π) := by
    apply eq_points
    intro x
    apply WeightedC0.ext
    intro y
    obtain ⟨z,rfl⟩ := (roll π).symm.surjective y
    change close p π (operator hp c t M a (basis p x)) ((roll π).symm z) =
      operator hp c' t M a' (close p π (basis p x)) ((roll π).symm z)
    rw [close_val,close_basis,apply_symm_apply,op_basis,op_basis,entry_rep h ha]
  exact DFunLike.congr_fun he v

lemma close_mul (τ π : Perm J) (v : Space p (Index B J)) :
    close p (τ*π) v = close p τ (close p π v) := by
  apply WeightedC0.ext
  intro y
  rw [close_val,close_val,close_val]
  rfl

lemma Twist.after (h : Twist π (evolve c n) c') (m : ℕ) :
    Twist π (evolve c (n+m)) (evolve c' m) := by
  intro i j
  rw [evolve,h,evolve,evolve,pow_add,pow_mul]

lemma Twist.join (h : Twist π (evolve c n) c') (h' : Twist τ (evolve c' m) c'') :
    Twist (τ*π) (evolve c (n+m)) c'' := by
  intro i j
  rw [show Option.map (τ*π) j = Option.map τ (Option.map π j) by cases j <;> rfl,
    h',h.after m]

lemma Twist.repeat (h : Twist π (evolve c n) c) (k : ℕ) :
    Twist (π^k) (evolve c (n*k)) c := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.mul_zero]
    intro i j
    cases j <;> simp [evolve]
  | succ k ih =>
    rw [pow_succ',Nat.mul_succ]
    exact ih.join h

lemma walk_congr (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ)
    {f g : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i) :
    walk hp c t f n = walk hp c t g n := by
  have he {S : Type} (u v : ℕ → Word.Op p S) (r : ℕ) (h : ∀ i < r, u i = v i) :
      Word.compose u r = Word.compose v r := by
    induction r with
    | zero => rw [Word.compose,Word.compose]
    | succ r ih =>
      rw [Word.compose,Word.compose,h r (Nat.lt_succ_self r),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
  funext M
  unfold walk
  refine he _ _ _ ?_
  intro i hi
  exact congrArg (operator hp (evolve c i) t M) (hf i hi)

theorem walk_add (hp : 5 ≤ p) (h : Twist π (evolve c n) c') (t : ℕ)
    {f g r : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i)
    (hr : ∀ i < m, ∀ j, f (n+i) j = r i (π j)) (M : Finset B) (v : Space p (Index B J)) :
    close p π (walk hp c t f (n+m) M v) =
      walk hp c' t r m M (close p π (walk hp c t g n M v)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,walk_congr hp c t hf]
    rfl
  | succ m ih =>
    rw [← Nat.add_assoc,walk_succ,walk_succ,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,close_operator hp (h.after m)
        (a':=r m) (fun j => (hr m (by omega) j).symm),ih (fun i hi => hr i (by omega))]

theorem cycle_add (hp : 5 ≤ p) (h : Twist π (evolve c n) c') (τ : Perm J) (t : ℕ)
    (z : J → Fin (p^n)) (d : J → Fin (p^m)) :
    cycle hp (τ*π) c t (Word.digit p (Digits.append p π z d)) (n+m) =
      fun M => (cycle hp τ c' t (Word.digit p d) m M).comp
        (cycle hp π c t (Word.digit p z) n M) := by
  funext M
  apply ContinuousLinearMap.ext
  intro v
  simp only [cycle,ContinuousLinearMap.comp_apply,close_mul]
  rw [walk_add hp h t (g:=Word.digit p z) (r:=Word.digit p d) (m:=m)
    (fun i hi => Digits.first_digit π z d hi) (fun i _ j => Digits.last_digit π z d i j)]

theorem cycle_digits (hp : 5 ≤ p) (h : Twist π (evolve c n) c')
    {z : J → Fin (p^n)} {I : Finset J} (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Branch c c' I.card π (p^n) (Grid.digits z) (cycle hp π c I.card (Word.digit p z) n) := by
  have he := (walk_branch hp c (Digits.read_digit hz)).comp (close_branch h I.card)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero,Word.digit_sum] at he
  exact he

theorem cycle_active' (hp : 5 ≤ p) (h : Twist π (evolve c n) c')
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle hp π c t f n) :=
  (walk_active hp c f t hn).then_branch (close_branch h t)

end Fruit.Raw
end
end
