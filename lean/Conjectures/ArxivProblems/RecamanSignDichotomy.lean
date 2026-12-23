import Mathlib

/- An independent proof of the sign dichotomy, developed while working on
   L-arxiv-problems-recaman-growth and L-arxiv-problems-recaman-down.
   This is the local proof disclosed in the original proposal by Carl.
   Context and problem statements: C. Chardine, Recamán's sequence at high
   altitude, arXiv:2612.03291v1, §§2 and 7, and Formal Conjectures.
   See also hirokidaichi/recaman-lean-research at e2f82ef98e1a48cd5b17da7670a25d4b10889759,
   NonpositivePeriodDrift.lean, for the separate positive drift implication.
   The first-passage argument below derives a periodic tail from positive
   quadratic limsup, without any assumption on arbitrary sign words. -/

namespace RecamanRecord

open Finset Filter

open scoped Topology BigOperators

noncomputable section

variable {a : ℕ → ℕ}

def Allowed (a : ℕ → ℕ) (n : ℕ) : Prop :=
  n+1 < a n ∧ ∀ i ≤ n, a i ≠ a n - (n+1)

open Classical in

structure Orbit (a : ℕ → ℕ) : Prop where
  start : a 0 = 0
  step : ∀ n : ℕ, a (n+1) = if Allowed a n then a n - (n+1) else a n + (n+1)

open Classical in

def stepSign (a : ℕ → ℕ) (n : ℕ) : ℤ := if Allowed a n then -1 else 1

theorem signed_step (ha : Orbit a) (n : ℕ) :
    (a (n+1) : ℤ) = a n + stepSign a n * (n+1 : ℤ) := by
  classical
  rw [ha.step]
  unfold stepSign
  split_ifs with h
  · have := h.1
    omega
  · omega

def Agree (a : ℕ → ℕ) (c d l : ℕ) : Prop :=
  ∀ i < l, stepSign a (c+i) = stepSign a (d+i)

def Record (a : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ i < c, a i < a c

def SameOrder (x y : ℤ) : Prop := (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0)

theorem affine_cmp {c d M : ℕ} (hc : M < c) (hd : c ≤ d)
    {z e : ℤ} (he : |e| ≤ (M : ℤ)) : SameOrder (z*c+e) (z*d+e) := by
  rw [abs_le] at he
  have pc : 0 ≤ (c : ℤ) := by positivity
  have pd : 0 ≤ (d : ℤ) := by positivity
  rcases lt_trichotomy z 0 with hn|hz|hp
  · have k : z ≤ -1 := by omega
    have h := mul_le_mul_of_nonneg_right k pc
    have h' := mul_le_mul_of_nonneg_right k pd
    unfold SameOrder
    omega
  · simp [SameOrder,hz]
  · have k : 1 ≤ z := by omega
    have h := mul_le_mul_of_nonneg_right k pc
    have h' := mul_le_mul_of_nonneg_right k pd
    unfold SameOrder
    omega

theorem offsets (ha : Orbit a) {c d l : ℕ} (h : Agree a c d l)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ l) :
    ∃ z e : ℤ, |e| ≤ (j:ℤ)*l ∧
      (a (c+j):ℤ) - a (c+i) = z*c+e ∧
      (a (d+j):ℤ) - a (d+i) = z*d+e := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨0,0,by simp; positivity, by simp, by simp⟩
  | succ j hij ih =>
    obtain ⟨z,e,he,hc,hd⟩ := ih (by omega)
    let s := stepSign a (c+j)
    refine ⟨z+s,e+s*(j+1 : ℤ),?_,?_,?_⟩
    · have hs : |s| = 1 := by simp [s,stepSign,apply_ite abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,hs,one_mul,abs_of_nonneg (show 0 ≤ (j:ℤ)+1 by positivity),Nat.cast_succ,add_mul]
      omega
    · rw [← Nat.add_assoc,signed_step ha]
      push_cast
      unfold s
      linarith
    · rw [← Nat.add_assoc,signed_step ha,← h j hj]
      push_cast
      unfold s
      linarith

theorem target_cmp (ha : Orbit a) {c d j : ℕ}
    (h : Agree a c d j) (hc : (j+1)^2 < c) (hd : c ≤ d)
    {i : ℕ} (hi : i ≤ j) :
    (a (c+i)+(c+j+1) < a (c+j) ↔ a (d+i)+(d+j+1) < a (d+j)) ∧
    (a (c+i)+(c+j+1) = a (c+j) ↔ a (d+i)+(d+j+1) = a (d+j)) := by
  obtain ⟨z,e,he,h1,h2⟩ := offsets ha h hi le_rfl
  have he' : |e - (j+1 : ℤ)| ≤ (↑((j+1)^2 : ℕ) : ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ (j:ℤ)+1 by positivity)]
    push_cast
    nlinarith
  have u := affine_cmp hc hd (z := z-1) he'
  simp only [sub_mul,one_mul] at u
  unfold SameOrder at u
  omega

theorem local_step {c j : ℕ} (hc : Record a c)
    (hs : a c+(c+j+1) < a (c+j)) :
    Allowed a (c+j) ↔ ∀ i ≤ j, a (c+i)+(c+j+1) ≠ a (c+j) := by
  constructor
  · intro h i hi
    have := h.2 (c+i) (by omega)
    omega
  · intro h
    refine ⟨by omega,?_⟩
    intro v hv
    by_cases hl : v < c
    · have := hc v hl
      omega
    · obtain ⟨k,rfl⟩ := Nat.le.dest (le_of_not_gt hl)
      have := h k (by omega)
      omega

theorem copy_step (ha : Orbit a) {c d j : ℕ}
    (h : Agree a c d j) (hc : (j+1)^2 < c) (hd : c ≤ d)
    (rc : Record a c) (rd : Record a d)
    (hs : a c+(c+j+1) < a (c+j)) : stepSign a (c+j) = stepSign a (d+j) := by
  have hs' := (target_cmp ha h hc hd (Nat.zero_le j)).1
  simp only [Nat.add_zero] at hs'
  have eq : Allowed a (c+j) ↔ Allowed a (d+j) := by
    rw [local_step rc hs,local_step rd (hs'.mp hs)]
    exact forall_congr' fun _ => forall_congr' fun hi =>
      not_congr (target_cmp ha h hc hd hi).2
  unfold stepSign
  split_ifs <;> tauto

structure Trigger (a : ℕ → ℕ) (c l p : ℕ) : Prop where
  pos : 0 < p
  large : (l+p+1)^2 < c
  first : Record a c
  next : Record a (c+p)
  pattern : Agree a c (c+p) l
  safe : ∀ j, l ≤ j → j < l+p → a c + (c+j+1) < a (c+j)

theorem run_block (ha : Orbit a) {c d l p : ℕ} (tr : Trigger a c l p)
    (hd : c ≤ d) (rd : Record a d) (hg : Agree a c d l) :
    Agree a c d (l+p) ∧ Record a (d+p) ∧ Agree a c (d+p) l := by
  have go (j : ℕ) (hj : j < l+p) : stepSign a (c+j) = stepSign a (d+j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hjl : j < l
      · exact hg j hjl
      · have prev : Agree a c d j := fun i hi => ih i hi (by omega)
        have lt : (j+1)^2 < c := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) tr.large
        exact copy_step ha prev lt hd tr.first rd (tr.safe j (by omega) hj)
  refine ⟨go,?_,?_⟩
  · have within (i : ℕ) (hi : i < p) : a (d+i) < a (d+p) := by
      obtain ⟨z,e,he,h1,h2⟩ := offsets ha (show Agree a c d (l+p) from go) hi.le (by omega)
      have le : |e| ≤ (↑((l+p+1)^2 : ℕ) : ℤ) := by
        refine he.trans ?_
        push_cast
        nlinarith
      have q := (affine_cmp tr.large hd (z := z) le).1
      have u := tr.next (c+i) (by omega)
      omega
    intro i hi
    by_cases hdi : i < d
    · exact lt_trans (rd i hdi) (show a d < a (d+p) by simpa using within 0 tr.pos)
    · obtain ⟨k,rfl⟩ := Nat.le.dest (le_of_not_gt hdi)
      exact within k (by omega)
  · intro i hi
    rw [tr.pattern i hi,Nat.add_assoc,Nat.add_assoc d]
    exact go _ (by omega)

def EventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ p > 0, ∃ c : ℕ, ∀ n ≥ c, stepSign a n = stepSign a (n+p)

theorem trigger_period (ha : Orbit a) {c l p : ℕ} (tr : Trigger a c l p) :
    EventuallyPeriodic a := by
  have blocks (q : ℕ) : Record a (c+q*p) ∧ Agree a c (c+q*p) l := by
    induction q with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      exact ⟨tr.first,fun _ _ => rfl⟩
    | succ q ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (run_block ha tr (by omega) ih.1 ih.2).2
  have shift (q r : ℕ) (hr : r < p) :
      stepSign a (c+q*p+r) = stepSign a (c+r) :=
    ((run_block ha tr (by omega) (blocks q).1 (blocks q).2).1 _ (by omega)).symm
  refine ⟨p,tr.pos,c,?_⟩
  intro n hn
  let q := (n-c)/p
  let r := (n-c) % p
  have hr : r < p := Nat.mod_lt _ tr.pos
  have e : n = c+q*p+r := by
    have h : r+q*p = n-c := Nat.mod_add_div' _ _
    omega
  rw [e,shift q r hr,show c+q*p+r+p = c+(q+1)*p+r by ring,shift (q+1) r hr]

def time (a : ℕ → ℕ) (N j : ℕ) : ℕ :=
  if h : ∃ t ≤ N, j*N ≤ a t then Nat.find h else N

theorem time_le (a : ℕ → ℕ) (N j : ℕ) : time a N j ≤ N := by
  unfold time
  split
  next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem time_reached {N j : ℕ} (h : j*N ≤ a N) : j*N ≤ a (time a N j) := by
  have e : ∃ t ≤ N, j*N ≤ a t := ⟨N,le_rfl,h⟩
  rw [time,dite_eq_left e]
  exact (Nat.find_spec e).2

theorem before_time {N j t : ℕ} (h : t < time a N j) : a t < j*N := by
  by_contra! ht
  have e : ∃ v ≤ N, j*N ≤ a v := ⟨t,h.le.trans (time_le a N j),ht⟩
  have h' : time a N j ≤ t := by
    rw [time,dite_eq_left e]
    exact Nat.find_min' e ⟨h.le.trans (time_le a N j),ht⟩
  omega

theorem time_mono (a : ℕ → ℕ) (N : ℕ) : Monotone (time a N) := by
  intro i j hij
  by_contra! h
  have hj := before_time h
  have hi : a (time a N j) < j*N := hj.trans_le (Nat.mul_le_mul_right N hij)
  unfold time at hi
  split at hi
  next hj' => exact (not_lt_of_ge (Nat.find_spec hj').2) hi
  next hj' =>
    rw [show time a N j = N by simp [time, hj']] at h
    exact (not_lt_of_ge (time_le a N i)) h

theorem step_bounds (ha : Orbit a) (i : ℕ) :
    a (i+1) ≤ a i + (i+1) ∧ a i ≤ a (i+1) + (i+1) := by
  rw [ha.step]
  split <;> omega

theorem time_upper (ha : Orbit a) {N : ℕ} (hn : 0 < N) (j : ℕ) :
    a (time a N j) < (j+1)*N := by
  have u := time_le a N j
  cases e : time a N j with
  | zero => rw [ha.start]; positivity
  | succ i =>
    have h := before_time (show i < time a N j by omega)
    rw [Nat.succ_mul]
    have v := (step_bounds ha i).1
    omega

structure Reached (a : ℕ → ℕ) (N h : ℕ) : Prop where
  pos : 0 < N
  hi : h*N ≤ a N

namespace Reached

variable {N h : ℕ} (hh : Reached a N h)

include hh

theorem lower {i : ℕ} (hi : i ≤ h) : i*N ≤ a (time a N i) :=
  time_reached ((Nat.mul_le_mul_right N hi).trans hh.hi)

theorem record {i : ℕ} (hi : i ≤ h) : Record a (time a N i) :=
  fun _ hl => (before_time hl).trans_le (hh.lower hi)

theorem strict (ha : Orbit a) {i j : ℕ} (hij : i < j) (hj : j ≤ h) :
    time a N i < time a N j := by
  refine (time_mono a N hij.le).lt_of_ne ?_
  intro e
  have u := time_upper ha hh.pos i
  rw [e] at u
  exact (not_le.mpr u) ((Nat.mul_le_mul_right N hij).trans (hh.lower hj))

theorem elapsed (ha : Orbit a) {i : ℕ} (hi : i ≤ h) : i ≤ time a N i := by
  induction i with
  | zero => omega
  | succ i ih => exact (ih (by omega)).trans_lt (hh.strict ha (by omega) hi)

end Reached

theorem drop_bound (ha : Orbit a) {N i t : ℕ} (hi : i ≤ t) (ht : t ≤ N) :
    a i ≤ a t + (t-i)*N := by
  induction t, hi using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    rw [show t+1-i = (t-i)+1 by omega, Nat.succ_mul]
    have := ih (by omega)
    have := (step_bounds ha t).2
    omega

def gap (T : ℕ → ℕ) (j : ℕ) : ℕ := T (j+1) - T j

def Fast (T : ℕ → ℕ) (K B j : ℕ) : Prop :=
  ∀ i, j ≤ i → i ≤ j+B → gap T i ≤ K+i-j

theorem protection (ha : Orbit a) {N h K B j k t : ℕ} (hh : Reached a N h)
    (hK : K+3 ≤ j) (hk : k ≤ j+B) (hk' : k ≤ h)
    (hf : Fast (time a N) K B j)
    (hl : time a N j ≤ t) (ht : t < time a N k) :
    a (time a N (j-(K+3))) + (t+1) < a t := by
  have hex : ∃ m, t < time a N m := ⟨k,ht⟩
  have hg := Nat.find_spec hex
  have hu : Nat.find hex ≤ k := Nat.find_min' hex ht
  have hj : j < Nat.find hex := by
    by_contra! hj
    exact (not_le.mpr hg) ((time_mono a N hj).trans hl)
  obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have h0 : time a N i ≤ t := le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega))
  rw [he, Nat.succ_eq_add_one] at hg
  have hi : i < k := by omega
  have hg' := hf i (by omega) (by omega)
  unfold gap at hg'
  have tv : t < N := ht.trans_le (time_le a N k)
  have hu' := time_upper ha hh.pos (j-(K+3))
  have hm : (j-(K+3)+1)*N + N + (t-time a N i)*N ≤ i*N := by
    rw [← Nat.succ_mul,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  have hp := hh.lower (hi.le.trans hk')
  have hd := drop_bound ha h0 tv.le
  omega

theorem time_distance {T : ℕ → ℕ} {K B j k : ℕ} (hj : j ≤ k)
    (hk : k ≤ j+B) (hf : Fast T K B j) :
    T k ≤ T j + B*(K+B) := by
  have le : T k ≤ T j + (k-j)*(K+B) := by
    induction k,hj using Nat.le_induction with
    | base => simp
    | succ i h ih =>
      rw [show i+1-j = (i-j)+1 by omega, Nat.succ_mul]
      have := ih (by omega)
      have f := hf i h (by omega)
      unfold gap at f
      omega
  exact le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : k-j ≤ B)) _)

section Counting

variable {T : ℕ → ℕ} {h K B R D : ℕ}

theorem past_cost (m : Monotone T) (h R : ℕ) :
    ∑ i ∈ range h, (T i - T (i-R)) ≤ R*T h := by
  rw [sum_tsub_distrib _ (fun i _ => m (Nat.sub_le i R)), Nat.sub_le_iff_le_add]
  induction R with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul]
    cases h with
    | zero => simp
    | succ n =>
      rw [sum_range_succ (fun i => T (i-r))] at ih
      rw [sum_range_succ' (fun i => T (i-r.succ))]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_sub]
      have := m (show n-r ≤ n+1 by omega)
      omega

def backCost (T : ℕ → ℕ) (R i : ℕ) : ℕ := T i - T (i-R)

def slow (T : ℕ → ℕ) (h R L : ℕ) : Finset ℕ :=
  (range h).filter fun j => L < backCost T R j

def width (D R : ℕ) : ℕ := 8 * R * (D+1)

theorem slow_card (m : Monotone T) (u : T h ≤ D*h) (hr : 0 < R) :
    8 * #(slow T h R (width D R)) ≤ h := by
  let s := slow T h R (width D R)
  have bound : (Finset.card s) * width D R ≤ R * (D*h) := by
    calc
      _ = ∑ _i ∈ s, width D R := by simp
      _ ≤ ∑ i ∈ s, backCost T R i :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ range h, backCost T R i :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ R * T h := past_cost m h R
      _ ≤ _ := Nat.mul_le_mul_left _ u
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R*(D+1) by positivity)
  calc
    _ = (Finset.card s) * width D R := by dsimp [s]; unfold width; ring
    _ ≤ _ := bound
    _ ≤ h * (R*(D+1)) := by nlinarith [Nat.zero_le (h*R)]

def mass (T : ℕ → ℕ) (h K : ℕ) : ℕ :=
  ∑ i ∈ range h, min (gap T i) K

def spoiled (T : ℕ → ℕ) (K B i : ℕ) : Finset ℕ :=
  (Icc (i-B) i).filter fun j => K+i-j < gap T i

theorem spoiled_card (T : ℕ → ℕ) (K B i : ℕ) :
    #(spoiled T K B i) ≤ min (gap T i) (K+B+1) - min (gap T i) K := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun j => K+i-j)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    rw [mem_Icc] at h1
    apply mem_Ico.mpr
    dsimp
    omega
  · intro j hj k hk e
    have h1 := (mem_Icc.mp (mem_filter.mp hj).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hk).1).2
    dsimp at e
    omega

theorem future_cost (T : ℕ → ℕ) (h K B : ℕ) :
    #((range h).biUnion (spoiled T K B)) ≤ mass T h (K+B+1) - mass T h K := by
  refine card_biUnion_le.trans ?_
  unfold mass
  rw [← sum_tsub_distrib _ (by intro i _; omega)]
  exact sum_le_sum fun i _ => spoiled_card T K B i

theorem scale (m : Monotone T) (u : T h ≤ D*h) (F : ℕ → ℕ) :
    ∃ i ∈ range (8*D+1), let k := F^[i] 1; 8 * (mass T h (F k) - mass T h k) ≤ h := by
  by_contra! bad
  have grow (i : ℕ) (hi : i ≤ 8*D+1) :
      i*h ≤ 8 * mass T h (F^[i] 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have b := bad i (mem_range.mpr hi)
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      have g := ih (by omega)
      omega
  have limit (K : ℕ) : mass T h K ≤ D*h := by
    unfold mass
    calc
      _ ≤ ∑ j ∈ range h, (T (j+1) - T j) := sum_le_sum fun _ _ => min_le_left _ _
      _ ≤ _ := by rw [sum_range_tsub m]; omega
  have b := bad (8*D) (mem_range.mpr (by omega))
  have g := grow (8*D) (by omega)
  rw [Nat.mul_assoc] at g
  have l := limit (F (F^[8*D] 1))
  omega

def edgeLoss (h A B : ℕ) : Finset ℕ := range A ∪ Ico (h-B) h

theorem good_set (m : Monotone T) (u : T h ≤ D*h) (hr : 0 < R)
    (cost : 8 * (mass T h (K+B+1) - mass T h K) ≤ h)
    {A : ℕ} (size : 4*(A+B) ≤ h) :
    ∃ s : Finset ℕ, h ≤ 2*(Finset.card s) ∧ ∀ j ∈ s, A ≤ j ∧ j+B < h ∧
      backCost T R j ≤ width D R ∧ Fast T K B j := by
  let b := (range h).biUnion (spoiled T K B)
  let w := slow T h R (width D R)
  let e := edgeLoss h A B
  let bad := e ∪ (w ∪ b)
  have ce : (Finset.card e) ≤ A+B := by
    unfold e edgeLoss
    refine (card_union_le _ _).trans ?_
    rw [card_range,Nat.card_Ico]
    omega
  have cw : 8*(Finset.card w) ≤ h := slow_card m u hr
  have cb : 8*(Finset.card b) ≤ h := (Nat.mul_le_mul_left 8 (future_cost T h K B)).trans cost
  have cd : (Finset.card bad) ≤ (Finset.card e)+((Finset.card w)+(Finset.card b)) :=
    (card_union_le e (w ∪ b)).trans (Nat.add_le_add_left (card_union_le w b) _)
  refine ⟨range h \ bad,?_,?_⟩
  · have := le_card_sdiff bad (range h)
    rw [card_range] at this
    omega
  intro j hj
  obtain ⟨hj,good⟩ := mem_sdiff.mp hj
  rw [mem_range] at hj
  simp only [bad,mem_union,not_or] at good
  have eg := good.1
  simp only [e,edgeLoss,mem_union,mem_Ico,mem_range] at eg
  have ja : A ≤ j := by omega
  have jb : j+B < h := by omega
  refine ⟨ja,jb,?_,?_⟩
  · by_contra! hbad
    exact good.2.1 (mem_filter.mpr ⟨mem_range.mpr hj,hbad⟩)
  · intro i hij hi
    by_contra! hbad
    exact good.2.2 (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_Icc.mpr (by omega),hbad⟩⟩)

theorem near_pair {α : Type} [Fintype α] [Nonempty α] (f : ℕ → α) (s : Finset ℕ)
    (bound : ∀ j ∈ s, j+B < h) (size : h ≤ 2*(Finset.card s)) (hp : 0 < h)
    (hb : B = 8 * Fintype.card α) :
    ∃ j ∈ s, ∃ k ∈ s, j < k ∧ k ≤ j+B ∧ f j = f k := by
  by_contra! hbad
  let g : ℕ × ℕ → α × ℕ := fun (j,v) => (f j,j+v)
  have hc : #(s ×ˢ range B) ≤ #((univ : Finset α) ×ˢ range h) := by
    apply card_le_card_of_injOn g
    · rintro ⟨j,v⟩ hj
      obtain ⟨hj,hv⟩ := mem_product.mp hj
      rw [mem_range] at hv
      have := bound j hj
      exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (show j+v < h by omega)⟩
    · rintro ⟨j,v⟩ hj ⟨k,w⟩ hk he
      obtain ⟨hj,hv⟩ := mem_product.mp hj
      obtain ⟨hk,hw⟩ := mem_product.mp hk
      rw [mem_range] at hv hw
      simp only [g,Prod.mk.injEq] at he
      rcases lt_trichotomy j k with h'|h'|h'
      · exact False.elim (hbad j hj k hk h' (by omega) he.1)
      · simp only [Prod.mk.injEq]
        omega
      · exact False.elim (hbad k hk j hj h' (by omega) he.1.symm)
  rw [card_product,card_product,card_range,card_range,card_univ,hb] at hc
  have lt : Fintype.card α*h < (Finset.card s)*(8*Fintype.card α) := by
    rw [← mul_assoc, mul_comm _ (Fintype.card α)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) Fintype.card_pos
  exact (not_le.mpr lt) hc

end Counting

abbrev Label (L : ℕ) := Fin (L+1) × (Fin L → Bool)

open Classical in

def label (a : ℕ → ℕ) (N R L j : ℕ) : Label L :=
  let T := time a N
  (⟨min (backCost T R j) L, by omega⟩,
   fun i => decide (Allowed a (T (j-R)+i.val)))

theorem label_agree {N R L j k : ℕ}
    (hj : backCost (time a N) R j ≤ L) (hk : backCost (time a N) R k ≤ L)
    (he : label a N R L j = label a N R L k) :
    backCost (time a N) R j = backCost (time a N) R k ∧
    Agree a (time a N (j-R)) (time a N (k-R)) (backCost (time a N) R j) := by
  constructor
  · have he' := congrArg (fun x : Label L => x.1.val) he
    simpa only [label,min_eq_left hj,min_eq_left hk] using he'
  · intro i hi
    have he' := congrArg (fun x : Label L => x.2 ⟨i,hi.trans_le hj⟩) he
    simp only [label,decide_eq_decide] at he'
    unfold stepSign
    split_ifs <;> tauto

def span (D K : ℕ) : ℕ := 8 * Fintype.card (Label (width D (K+3)))

def delay (D K : ℕ) : ℕ :=
  (width D (K+3) + span D K * (K + span D K) + 1)^2 + (K+3) + 1

theorem trigger_at_scale (ha : Orbit a) {N h D K : ℕ} (hh : Reached a N h)
    (hn : N ≤ D*h) (hsize : 4*(delay D K + span D K) ≤ h)
    (cost : 8 * (mass (time a N) h (K+span D K+1) - mass (time a N) h K) ≤ h) :
    ∃ c l p, Trigger a c l p := by
  let T := time a N
  let R := K+3
  let B := span D K
  let L := width D R
  let f := label a N R L
  have tm : Monotone T := time_mono a N
  have u := (time_le a N h).trans hn
  obtain ⟨s,hs,good⟩ := good_set tm u (show 0 < R by unfold R; omega) cost hsize
  have hp : 0 < h := by unfold delay at hsize; omega
  obtain ⟨j,js,k,ks,jk,kb,he⟩ :=
    near_pair f s (fun _ i => (good _ i).2.1) hs hp (show span D K = 8 * Fintype.card (Label L) from rfl)
  obtain ⟨ja,jb,jl,jf⟩ := good j js
  obtain ⟨_,kh,kl,_⟩ := good k ks
  obtain ⟨leq,eqs⟩ := label_agree jl kl he
  let c := T (j-R)
  let l := T j - c
  let p := T k - T j
  have hj : T j < T k := hh.strict ha jk (by omega)
  have hj' : c ≤ T j := tm (Nat.sub_le _ _)
  have hk' : T (k-R) ≤ T k := tm (Nat.sub_le _ _)
  change T j - c = T k - T (k-R) at leq
  have ceq : c+p = T (k-R) := by unfold p; omega
  refine ⟨c,l,p,by unfold p; omega,?_,hh.record (by omega),?_,?_,?_⟩
  · have h0 : j-R ≤ c := hh.elapsed ha (by omega)
    have h1 : p ≤ B*(K+B) := Nat.sub_le_iff_le_add'.mpr (time_distance jk.le kb jf)
    have h2 : l ≤ L := jl
    apply lt_of_le_of_lt (Nat.pow_le_pow_left
      (show l+p+1 ≤ L+B*(K+B)+1 by omega) 2)
    unfold delay at ja
    change (L+B*(K+B)+1)^2 + R+1 ≤ j at ja
    omega
  · rw [ceq]
    exact hh.record (by omega)
  · rw [ceq]
    exact eqs
  · intro i hi hi'
    have hr : K+3 ≤ j := by unfold delay at ja; omega
    apply protection ha hh hr kb (by omega) jf
    · change T j ≤ c+i
      unfold l at hi
      omega
    · change c+i < T k
      unfold p l at hi'
      omega

theorem trigger_large (ha : Orbit a) (D : ℕ) :
    ∃ H : ℕ, ∀ N h : ℕ, H ≤ h → N ≤ D*h → Reached a N h → EventuallyPeriodic a := by
  let F := fun K => K+span D K+1
  let f := fun i => 4*(delay D (F^[i] 1) + span D (F^[i] 1))
  refine ⟨(range (8*D+1)).sup f,?_⟩
  intro N h hH hu hh
  obtain ⟨i,hi,hc⟩ := scale (time_mono a N) ((time_le a N h).trans hu) F
  have hs : f i ≤ h := (le_sup hi).trans hH
  obtain ⟨_,_,_,ht⟩ := trigger_at_scale ha hh hu hs hc
  exact trigger_period ha ht

theorem large_ratio_periodic (ha : Orbit a) {d : ℕ} (hd : 0 < d) :
    ∃ n : ℕ, ∀ N ≥ n, N*N ≤ d*a N → EventuallyPeriodic a := by
  obtain ⟨H,ok⟩ := trigger_large ha (2*d)
  refine ⟨(H+1)*d,?_⟩
  intro N hN hc
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hh := (Nat.le_div_iff_mul_le hd).2 hN
  apply ok N (N/d) (by omega)
  · have hm := Nat.mod_add_div N d
    have hl := Nat.mod_lt N hd
    have hu := Nat.mul_le_mul_left d (show 1 ≤ N/d by omega)
    rw [Nat.mul_one] at hu
    rw [Nat.mul_assoc]
    omega
  · refine ⟨hn,Nat.le_of_mul_le_mul_left ?_ hd⟩
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N (Nat.mul_div_le N d)).trans hc

def Growth (a : ℕ → ℕ) (b : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (a N : ℝ) / (N : ℝ)^2) atTop (𝓝 b)

def Frequency (a : ℕ → ℕ) (q : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Icc 1 N).filter fun n => a n < a (n-1)).card : ℝ) / N)
    atTop (𝓝 q)

theorem growth_of_aperiodic (ha : Orbit a) (h : ¬ EventuallyPeriodic a) : Growth a 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨n,hn⟩ := large_ratio_periodic ha (Nat.succ_pos d)
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop (0:ℕ)] with N hN hp
  have hlt : (d+1)*a N < N*N := lt_of_not_ge fun v => h (hn N hN v)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ hd
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,sq,mul_comm]
  exact_mod_cast hlt

def balance (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, stepSign a i

theorem balance_add (a : ℕ → ℕ) (n : ℕ) :
    balance a (n+1) = balance a n + stepSign a n := sum_range_succ _ _

theorem sign_options (a : ℕ → ℕ) (n : ℕ) :
    stepSign a n = -1 ∨ stepSign a n = 1 := by
  unfold stepSign
  split <;> simp

theorem count_identity (ha : Orbit a) (n : ℕ) :
    balance a n = (n : ℤ) - 2 * ((#((Icc 1 n).filter fun i => a i < a (i-1))) : ℤ) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have ex : n+1 ∉ (Icc 1 n).filter (fun i => a i < a (i-1)) := by simp
    have hs := signed_step ha n
    rw [balance_add,ih,e,filter_insert]
    simp only [Nat.add_sub_cancel]
    rcases sign_options a n with h|h
    · rw [h] at hs
      rw [ite_eq_left (by omega),card_insert_of_notMem ex]
      omega
    · rw [h] at hs
      rw [ite_eq_right (by omega)]
      omega

theorem abel (ha : Orbit a) (n : ℕ) :
    (balance a n : ℝ) = (a n : ℝ) / n +
      ∑ i ∈ range n, (a i : ℝ) / ((i:ℝ)*(i+1)) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [balance_add,sum_range_succ]
    have hs : (a (n+1):ℝ) = a n + (stepSign a n:ℝ)*((n:ℝ)+1) := by
      exact_mod_cast signed_step ha n
    push_cast
    rw [ih,hs]
    cases n with
    | zero => simp [ha.start]
    | succ n =>
      have hp : (n.succ:ℝ) ≠ 0 := by positivity
      have hp' : (n.succ:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring

theorem balance_limit (ha : Orbit a) {b : ℝ} (hb : Growth a b) :
    Tendsto (fun n : ℕ => (balance a n : ℝ) / n) atTop (𝓝 (b+b)) := by
  have aux : Tendsto (fun i : ℕ => (a i : ℝ) / ((i:ℝ)*(i+1))) atTop (𝓝 b) := by
    have h := (show Tendsto _ _ _ from hb).mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
    field_simp
  apply ((show Tendsto _ _ _ from hb).add aux.cesaro).congr'
  filter_upwards with i
  rw [abel ha]
  ring

theorem frequency_of_growth (ha : Orbit a) {b : ℝ} (hb : Growth a b) :
    Frequency a (1/2-b) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)/2)).sub ((balance_limit ha hb).div_const 2)
  rw [show (b+b)/2=b by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  rw [count_identity ha]
  push_cast
  field_simp
  ring

theorem harmonic_bound (ha : Orbit a) (n : ℕ) :
    ∑ i ∈ range (n+1), (1:ℝ) / (i+1) ≤ 1 + 2 * (balance a n : ℝ) := by
  let u := fun i : ℕ => (a i : ℝ) / ((i:ℝ)*(i+1))
  have hpair (i : ℕ) : (1:ℝ) / ((i:ℝ)+1+1) ≤ u i + u (i+1) := by
    have h : i+1 ≤ a i + a (i+1) := by
      have e := signed_step ha i
      rcases sign_options a i with h|h <;> rw [h] at e <;> omega
    have h' : (i:ℝ)+1 ≤ a i + (a (i+1):ℝ) := by exact_mod_cast h
    have hu : (a i : ℝ) / (((i:ℝ)+1)*(i+1+1)) ≤ u i := by
      by_cases hz : i = 0
      · simp [u,hz,ha.start]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    refine le_trans ?_ (add_le_add_left hu _)
    unfold u
    rw [Nat.cast_add_one, ← add_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (i:ℝ)+1 by positivity)]
  have hs := sum_le_sum (s := range n) (fun i _ => hpair i)
  rw [sum_add_distrib] at hs
  have eq := sum_range_succ' u n
  rw [sum_range_succ,show u 0 = 0 by simp [u]] at eq
  have he : (balance a n : ℝ) = (a n : ℝ) / n + ∑ i ∈ range n, u i := abel ha n
  have hu : u n ≤ (a n : ℝ)/n := by
    by_cases hz : n = 0
    · simp [u,hz]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [sum_range_succ']
  simp only [Nat.cast_zero,Nat.cast_add_one,zero_add,div_one]
  linarith [(show 0 ≤ (a n : ℝ)/n by positivity)]

theorem balance_diverges (ha : Orbit a) :
    Tendsto (balance a) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hh := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hh.eventually (eventually_ge_atTop (1+2*(b:ℝ))))
  filter_upwards [eventually_ge_atTop n] with i hi
  have h := (hn (i+1) (by omega)).trans (harmonic_bound ha i)
  exact_mod_cast (show (b:ℝ) ≤ (balance a i:ℝ) by linarith)

theorem period_difference {c p : ℕ} (per : ∀ n ≥ c, stepSign a n = stepSign a (n+p))
    {n : ℕ} (h : c ≤ n) :
    balance a (n+p) - balance a n = balance a (c+p) - balance a c := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show n+1+p=n+p+1 by omega, balance_add, balance_add a n,per n hn]
    omega

theorem period_positive (ha : Orbit a) {c p : ℕ} (hp : 0 < p)
    (per : ∀ n ≥ c, stepSign a n = stepSign a (n+p)) :
    0 < balance a (c+p) - balance a c := by
  by_contra! hd
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((balance_diverges ha).eventually (eventually_gt_atTop (balance a c)))
  have lim (k : ℕ) : balance a (c+k*p) ≤ balance a c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have := period_difference per (show c ≤ c+k*p by omega)
      omega
  have le : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  exact not_lt_of_ge (lim n) (hn _ (by omega))

theorem periodic_bounded (f : ℕ → ℤ) {c p : ℕ} (hp : 0 < p)
    (per : ∀ n ≥ c, f (n+p) = f n) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ n, |f n| ≤ C := by
  refine ⟨∑ i ∈ range (c+p), |f i|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < c+p
    · exact single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_range.mpr h)
    have h' := per (n-p) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ n)] at h'
    rw [h']
    exact ih _ (by omega)

theorem balance_error {c p : ℕ} (hp : 0 < p)
    (per : ∀ n ≥ c, stepSign a n = stepSign a (n+p))
    {d : ℤ} (hd : d = balance a (c+p) - balance a c) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ n, |p * balance a n - d * (n:ℤ)| ≤ C := by
  apply periodic_bounded _ hp (c := c)
  intro n hn
  have h := period_difference per hn
  push_cast
  rw [show balance a (n+p) = balance a n + d by omega]
  ring

theorem quadratic_error (ha : Orbit a) {p : ℕ} {d C : ℤ}
    (hd : 0 < d) (bound : ∀ n, |p * balance a n - d * (n:ℤ)| ≤ C) (n : ℕ) :
    |2*(p:ℤ)*a n - d*n^2| ≤ (4*C+d)*n := by
  let E := fun i : ℕ => p * balance a i - d * (i:ℤ)
  let R := fun i : ℕ => 2*(p:ℤ)*a i - d*i*(i+1:ℤ) - 2*(i:ℤ)*E i
  have h (i : ℕ) : |R i| ≤ 2*(i:ℤ)*C := by
    induction i with
    | zero => simp [R,ha.start]
    | succ i ih =>
      have he : R (i+1) = R i - 2*E i := by
        unfold R E
        rw [balance_add, signed_step ha]
        push_cast
        ring
      rw [he,Nat.cast_succ]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
      have hi : |E i| ≤ C := bound i
      linarith
  have he : 2*(p:ℤ)*a n - d*n^2 = R n + 2*(n:ℤ)*E n + d*n := by
    unfold R
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul d,abs_of_pos hd,abs_of_nonneg (by positivity : (0:ℤ) ≤ n)]
  have h' := abs_add_le (R n) (2*(n:ℤ)*E n)
  rw [abs_mul (2*(n:ℤ)), abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*n)] at h'
  have hb : |E n| ≤ C := bound n
  linarith [h n,mul_le_mul_of_nonneg_left hb (show (0:ℤ) ≤ n by positivity)]

theorem growth_from_error {p : ℕ} {d C : ℤ} (hp : 0 < p)
    (h : ∀ n : ℕ, |2*(p:ℤ)*a n - d*n^2| ≤ C*n) :
    Growth a (d/(2*p : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hy : Tendsto (fun n : ℕ => ((C:ℝ)/(2*p))/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)] with n hεn hn
  have hb : |2*(p:ℝ)*a n - (d:ℝ)*(n:ℝ)^2| ≤ (C:ℝ)*n := by exact_mod_cast h n
  rw [Real.dist_eq,show (a n:ℝ)/(n:ℝ)^2-d/(2*p:ℝ) =
      (2*(p:ℝ)*a n - (d:ℝ)*(n:ℝ)^2)/(2*p*(n:ℝ)^2) by field_simp]
  rw [abs_div,abs_of_pos (show 0 < 2*(p:ℝ)*(n:ℝ)^2 by positivity)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hb (by positivity)) ?_
  convert hεn using 1
  field_simp

theorem actual_sign (ha : Orbit a) (i : ℕ) :
    (if a i < a (i+1) then (1:ℤ) else -1) = stepSign a i := by
  have e := signed_step ha i
  rcases sign_options a i with h|h <;> rw [h] at e <;> split <;> omega

theorem dichotomy (ha : Orbit a) :
    ∃ p d : ℕ, 0 < p ∧ d ≤ p ∧ Growth a ((d:ℝ)/(2*p)) ∧ Frequency a (1/2-(d:ℝ)/(2*p)) ∧
    ((d = 0 ∧ ¬ EventuallyPeriodic a) ∨
     (0 < d ∧ ∃ c : ℕ, (∀ n ≥ c, stepSign a n = stepSign a (n+p)) ∧
        ∑ i ∈ range p, stepSign a (c+i) = (d:ℤ))) := by
  by_cases h : EventuallyPeriodic a
  · obtain ⟨p,hp,c,per⟩ := h
    let d := balance a (c+p) - balance a c
    have hd : 0 < d := period_positive ha hp per
    have e : ∑ i ∈ range p, stepSign a (c+i) = d := by
      unfold d balance
      rw [sum_range_add]
      omega
    have le : d ≤ p := by
      rw [← e]
      calc
        _ ≤ ∑ _i ∈ range p, (1:ℤ) := sum_le_sum fun i _ => by
          rcases sign_options a (c+i) with v|v <;> omega
        _ = _ := by simp
    obtain ⟨C,_,hb⟩ := balance_error hp per (d := d) rfl
    have hg : Growth a ((d.toNat:ℝ)/(2*p)) := by
      have eq : (d.toNat:ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
      rw [eq]
      exact growth_from_error hp (quadratic_error ha hd hb)
    exact ⟨p,d.toNat,hp,by omega,hg,frequency_of_growth ha hg,
      Or.inr ⟨by omega,c,per,by omega⟩⟩
  · have hg := growth_of_aperiodic ha h
    exact ⟨1,0,by decide,by decide,by simpa using hg,
      by simpa using frequency_of_growth ha hg,Or.inl ⟨rfl,h⟩⟩

end

end RecamanRecord

theorem Conjectures.ArxivProblems.RecamanSignDichotomy : (by
  classical
  exact
    ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, a (n+1) = if n+1 < a n ∧ (∀ i ≤ n, a i ≠ a n-(n+1))
                         then a n-(n+1) else a n+(n+1)) →
    let s : ℕ → ℤ := fun n => if a n < a (n+1) then 1 else -1
    ∃ p d : ℕ, 0 < p ∧ d ≤ p ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)^2)
        Filter.atTop (nhds ((d:ℝ)/(2*p))) ∧
      Filter.Tendsto (fun n : ℕ =>
        ((((Finset.Icc 1 n).filter fun i => a i < a (i-1)).card : ℝ) / n))
        Filter.atTop (nhds (1/2 - (d:ℝ)/(2*p))) ∧
      ((d = 0 ∧ ¬ ∃ q > 0, ∃ c : ℕ, ∀ n ≥ c, s n = s (n+q)) ∨
       (0 < d ∧ ∃ c : ℕ, (∀ n ≥ c, s n = s (n+p)) ∧
         ∑ i ∈ Finset.range p, s (c+i) = (d:ℤ)))) := by
  intro a h0 hstep
  have ha : RecamanRecord.Orbit a := by
    refine ⟨h0,fun n => ?_⟩
    rw [hstep]
    unfold RecamanRecord.Allowed
    split_ifs <;> rfl
  dsimp only
  simp_rw [RecamanRecord.actual_sign ha]
  exact RecamanRecord.dichotomy ha
