import Conjectures.ArxivProblems.KendallPerfect.Core
open Equiv Function Finset
namespace Kendall
noncomputable section
variable {n : ℕ}
def rot (C : Finset (G n)) (a : G n) : Finset (G n) :=
  univ.filter fun b => a*b ∈ C

lemma rotate {C : Finset (G n)} (hc : Cover C) (a : G n) : Cover (rot C a) := by
  intro π
  obtain ⟨b,⟨hb,h⟩,hu⟩ := hc (a*π)
  refine ⟨a⁻¹*b,⟨by simpa [rot] using hb,?_⟩,?_⟩
  · rcases h with h | ⟨i,j,hij,h⟩
    · exact Or.inl (by rw [←h,inv_mul_cancel_left])
    exact Or.inr ⟨i,j,hij,by rw [mul_assoc,←h,inv_mul_cancel_left]⟩
  · rintro x ⟨hx,hx'⟩
    have e : a*x = b := by
      apply hu
      refine ⟨by simpa [rot] using hx,?_⟩
      rcases hx' with rfl|⟨i,j,hij,rfl⟩
      · exact Or.inl rfl
      exact Or.inr ⟨i,j,hij,(mul_assoc _ _ _).symm⟩
    simp [←e]

lemma avg (C : Finset (G n)) (t : Word n) (σ : G n) :
    ∑ a : G n, centers (rot C a) t σ = vol t * ∑ a, flag C a := by
  classical
  unfold centers
  rw [sum_comm]
  have h (g : blocks t) :
      ∑ a : G n, flag (rot C a) (g.val*σ) = ∑ a, flag C a := by
    rw [←Equiv.sum_comp (Equiv.mulRight (g.val*σ)) (flag C)]
    simp [flag,rot,mul_assoc]
  simp_rw [h]
  simp [vol]

lemma big_center {C : Finset (G n)} (hc : Cover C) (t : Word n) (σ : G n) :
    ∃ a : G n, (vol t : ℤ) ≤ ((n:ℤ)+1)*centers (rot C a) t σ := by
  classical
  have h (a : G n) :
      centers (rot C a) t σ + ∑ i, centers (rot C a) t (σ * s i) = vol t := by
    unfold centers
    rw [Finset.sum_comm (s:=univ (α:=Fin n)),←sum_add_distrib]
    simp_rw [←mul_assoc,equation (rotate hc a)]
    simp [vol]
  have e := sum_congr (s₁:=univ) rfl (fun a _ => h a)
  rw [sum_add_distrib,sum_comm (s:=univ (α:=G n)) (t:=univ (α:=Fin n))] at e
  simp_rw [avg] at e
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  by_contra! hn
  have f := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hn a)
  rw [←mul_sum,avg] at f
  linarith

lemma tag_factor {p : ℕ} (hn : n+1=2*p) (hp : 3 ≤ p) :
    vol (n:=n) (tag p) ∣ (p-1).factorial^2 * 2 := by
  let m (i : Fin 3) := Fintype.card {x : Fin (n+1) // tag p x = i}
  have h : vol (n:=n) (tag p) ∣ (m 0).factorial * (m 1).factorial * (m 2).factorial := by
    rw [←Fin.prod_univ_three (fun i => (m i).factorial)]
    exact bound _
  rw [sq]
  apply dvd_trans h
  apply Nat.mul_dvd_mul
  · exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (tag_bound hn hp 0))
      (Nat.factorial_dvd_factorial (tag_bound hn hp 1))
  exact Nat.factorial_dvd_factorial (show m 2 ≤ 2 from tag_bound hn hp 2)
lemma impossible_dual {C : Finset (G n)} (hc : Cover C) (t : Word n) (v : W)
    (L D H k : ℕ) (F : W → ℤ)
    (hv : v ∈ orbit (List.ofFn t)) (hh : vol t ∣ H)
    (hk : (n+1)*k < H)
    (hf : ∀ w ∈ orbit (List.ofFn t), (0:ℤ) ≤ action n w F)
    (hroot : (L:ℤ) ≤ action n v F)
    (hs : (∑ w ∈ (orbit (List.ofFn t)).toFinset, F w) ≤ D)
    (he : H*D < L*(k+1)) : False := by
  classical
  obtain ⟨m,hm⟩ := hh
  obtain ⟨σ,hσ⟩ := perm_has ((orbit_iff _ _).mp hv).symm t [] ⟨1,rfl⟩
  change encode t σ = v at hσ
  obtain ⟨a,ha⟩ := big_center hc t σ
  let X := atWord (rot C a) t
  have hx (w : W) : 0 ≤ X w := by
    unfold X atWord
    split
    · unfold centers
      apply sum_nonneg
      intro g _
      unfold flag
      split <;> simp
    exact le_rfl
  have h1 : (vol t : ℤ) ≤ ((n:ℤ)+1)*X v := by
    simpa only [X,←hσ,at_encode] using ha
  have h2 : (H : ℤ) = vol t * (m:ℤ) := by exact_mod_cast hm
  have h3 : ((n:ℤ)+1)*k < H := by exact_mod_cast hk
  have h4 : (k:ℤ)+1 ≤ X v*m := by
    suffices (k:ℤ) < X v*m by omega
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ (n:ℤ)+1 by omega)
    rw [←mul_assoc]
    exact h3.trans_le (h2.le.trans (mul_le_mul_of_nonneg_right h1 (by omega)))
  let V := (orbit (List.ofFn t)).toFinset
  have hl : (L:ℤ)*X v ≤ ∑ w ∈ V, action n w F * X w := by
    apply (mul_le_mul_of_nonneg_right hroot (hx v)).trans
    exact single_le_sum (fun w hw =>
      mul_nonneg (hf w (List.mem_toFinset.mp hw)) (hx w)) (List.mem_toFinset.mpr hv)
  unfold V at hl
  rw [←transfer] at hl
  have rwX (w : W) (hw : w ∈ (orbit (List.ofFn t)).toFinset) :
      F w * action n w X = F w * (vol t:ℤ) := by
    exact congrArg (F w * ·) (row_value (rotate hc a) t w (List.mem_toFinset.mp hw))
  rw [sum_congr rfl rwX,←sum_mul] at hl
  have hi := hl.trans (mul_le_mul_of_nonneg_right hs (show (0:ℤ) ≤ vol t by omega))
  have h5 : (H:ℤ)*D < L*((k:ℤ)+1) := by exact_mod_cast he
  have h6 := (mul_le_mul_of_nonneg_left h4 (show (0:ℤ) ≤ L by omega))
  rw [←mul_assoc] at h6
  have h7 := h6.trans (mul_le_mul_of_nonneg_right hi (show (0:ℤ) ≤ m by omega))
  rw [mul_assoc,←h2,mul_comm (D:ℤ)] at h7
  exact h5.not_ge h7
namespace Weights

def digit (v i : ℕ) := (v / 79228162514264337593543950336^i) % 79228162514264337593543950336
def rep := (79228162514264337593543950336^625 - 1) / 79228162514264337593543950335
def bounded (v r : ℕ) : Bool := v &&& (r*rep) == v

lemma digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (96*i)) % 2^96 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.and_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_and]

lemma digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (96*i)) % 2^96 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.or_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_or]

lemma full_digit (x i : ℕ) : digit x i &&& 79228162514264337593543950335 = digit x i := by
  change digit x i &&& (2^96 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

lemma digit_right (x i k : ℕ) :
    digit (x / 79228162514264337593543950336^k) i = digit x (k+i) := by
  rw [digit,digit,pow_add,Nat.div_div_eq_div_mul]

lemma digit_left (x i k : ℕ) :
    digit (x * 79228162514264337593543950336^k) (i+k) = digit x i := by
  rw [digit,digit,add_comm i,pow_add,mul_comm x,Nat.mul_div_mul_left _ _
    (Nat.pow_pos (by decide))]

def stripe : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 79228162514264337593543950336 * stripe k

lemma stripe_ok (k : ℕ) : 79228162514264337593543950335 * stripe k + 1 = 79228162514264337593543950336^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stripe,pow_succ,←ih]; ring

lemma rep_eq : rep = stripe 625 := by
  unfold rep
  rw [←stripe_ok,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

lemma stripe_digits (r : ℕ) (hr : r < 79228162514264337593543950336) (k i : ℕ) :
    digit (r * stripe k) i ≤ r := by
  induction k generalizing i with
  | zero => simp [stripe,digit]
  | succ k ih =>
    rw [stripe,show r*(1+79228162514264337593543950336*stripe k)=r+79228162514264337593543950336*(r*stripe k) by ring]
    cases i with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    | succ i =>
      rw [add_comm i 1,←digit_right,pow_one,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr,zero_add]
      exact ih _

lemma capped {x r : ℕ} (h : bounded x r = true) (hr : r < 79228162514264337593543950336) (i : ℕ) :
    digit x i ≤ r := by
  rw [bounded,beq_iff_eq,rep_eq] at h
  rw [←h,digit_and]
  exact Nat.and_le_right.trans (stripe_digits _ hr _ _)

lemma digit_add (x y : ℕ) (h : ∀ i, digit x i + digit y i < 79228162514264337593543950336) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  have e (j : ℕ) : (x+y)/79228162514264337593543950336^j = x/79228162514264337593543950336^j + y/79228162514264337593543950336^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul x,
        ←Nat.div_div_eq_div_mul y,ih]
      have g := h j
      unfold digit at g
      omega
  unfold digit
  rw [e]
  have g := h i
  unfold digit at g
  omega

theorem digit_sum (l : List ℕ) (r : ℕ)
    (h : ∀ x ∈ l, ∀ i, digit x i ≤ r) (hL : l.length*r < 79228162514264337593543950336) (i : ℕ) :
    digit l.sum i = (l.map (fun x => digit x i)).sum ∧ digit l.sum i ≤ l.length*r := by
  induction l generalizing i with
  | nil => simp [digit]
  | cons a l ih =>
    rw [List.length_cons,add_mul,one_mul] at hL ⊢
    have ha := h a List.mem_cons_self
    have g (j : ℕ) := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) j
    have e (j : ℕ) : digit a j + digit l.sum j < 79228162514264337593543950336 := by
      have := ha j
      have := (g j).2
      omega
    rw [List.sum_cons,digit_add _ _ e,List.map_cons,List.sum_cons]
    have := ha i
    have := g i
    omega

lemma digit_mul (x r n : ℕ) (h : ∀ i, digit x i ≤ r) (g : n*r < 79228162514264337593543950336) (i : ℕ) :
    digit (n*x) i = n*digit x i := by
  have hh := digit_sum (List.replicate n x) r (fun y hy => by
    rw [(List.mem_replicate.mp hy).2]; exact h) (by simpa using g) i
  simpa [List.map_replicate] using hh.1
abbrev bias : ℕ := 4835703278458516698824704
abbrev fence : ℕ := 39614081257132168796771975168
abbrev top : ℕ := 9671406556917033397649407
abbrev radix : ℕ := 79228162514264337593543950336

lemma inside (r : ℕ) (hr : r < radix) (i k : ℕ) (hi : i < k) :
    digit (r * stripe k) i = r := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [stripe,show r*(1+radix*stripe k)=r+radix*(r*stripe k) by ring]
    cases i with
    | zero => simp [digit,radix,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    | succ i =>
      rw [add_comm i 1,←digit_right,pow_one,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr,zero_add]
      exact ih i (by omega)

def above (v r g : ℕ) := ((v + ((fence-r)*rep)) &&& g) == g

lemma above_ok {v r g i : ℕ} (hv : ∀ j, digit v j < fence) (hr : r ≤ fence)
    (hi : i < 625) (hg : digit g i = fence) (h : above v r g = true) :
    r ≤ digit v i := by
  rw [above,beq_iff_eq,rep_eq] at h
  have he := congrArg (fun x => digit x i) h
  have hh : fence-r < radix := by unfold fence radix; omega
  have hz (j : ℕ) : digit v j + digit ((fence-r) * stripe 625) j < radix := by
    have := stripe_digits _ hh 625 j
    have := hv j
    unfold fence radix at *
    omega
  change digit (_ &&& g) i = digit g i at he
  rw [digit_and,digit_add _ _ hz,inside _ hh _ _ hi,hg] at he
  have ht := Nat.and_le_left (n:=digit v i + (fence-r)) (m:=fence)
  omega

def zeroRow := bias*rep

lemma zero_at (i : ℕ) (hi : i < 625) : digit zeroRow i = bias := by
  rw [zeroRow,rep_eq,inside _ (by decide) _ _ hi]

def skel (w : W) : W := w.map fun x => if x.val = 2 then 2 else 0
def body (w : W) : W := w.filter (fun x => x.val != 2)

def indexB : W → ℕ
  | [] => 0
  | a::b => (if a.val = 0 then 1 else 0) + 2*indexB b

def dest : ℕ → W → ℕ
  | 0,a::b::_ => if a.val+b.val = 0 then 0 else 99
  | i+1,a::b => if a.val = 0 then dest i b + 1 else dest i b
  | _,_ => 99

def slot (s : W) := s.idxOf 2 + 25*(s.length - 2 - s.reverse.idxOf 2)

def adjacent (i x : ℕ) :=
  let q := 2^i
  let u := x/q % 4
  if u=1 then x+q else if u=2 then x-q else x

lemma exch_end (i : ℕ) (w : W) (h : w.length ≤ i+1) : exch i w = w := by
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · rfl
    · rfl
    simp at h
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      rw [exch,ih]
      simpa using h

lemma split_exch (i : ℕ) (w : W) :
    skel (exch i w) = exch i (skel w) ∧ body (exch i w) = exch (dest i (skel w)) (body w) ∨
    skel (exch i w) = exch i (skel w) ∧ body (exch i w) = body w ∧ 99 ≤ dest i (skel w) := by
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · right
      fin_cases a <;> exact ⟨rfl,rfl,le_rfl⟩
    fin_cases a <;> fin_cases b <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl,le_rfl⟩
  | succ i ih =>
    cases w with
    | nil => exact Or.inr ⟨rfl,rfl,le_rfl⟩
    | cons a w =>
      rcases ih w with ⟨e,f⟩|⟨e,f,g⟩
      · left
        fin_cases a <;> simp [exch,skel,body,dest] at e f ⊢ <;> simp [e,f]
      right
      fin_cases a <;> simp [exch,skel,body,dest] at e f g ⊢ <;> simp [e,f] <;> omega


lemma ix_ex (i : ℕ) (b : W) (hi : i+1 < b.length) :
    indexB (exch i b) = adjacent i (indexB b) := by
  induction i generalizing b with
  | zero =>
    rcases b with _|⟨a,_|⟨c,b⟩⟩
    · simp at hi
    · simp at hi
    fin_cases a <;> fin_cases c <;>
      simp [exch,indexB,adjacent] <;> split_ifs <;> omega
  | succ i ih =>
    cases b with
    | nil => simp at hi
    | cons c b =>
      rw [exch,indexB,indexB,ih b (by simp at hi;omega)]
      have eg (u x : ℕ) (hu : u ≤ 1) :
          (u+2*x)/2^(i+1) = x/2^i := by
        rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (show u < 2 by omega),zero_add]
      unfold adjacent
      dsimp only
      rw [eg _ _ (by split <;> decide),pow_succ]
      have pp : 0 < 2^i := Nat.pow_pos (by decide)
      have f (x : ℕ) (he : x / 2^i % 4 = 2) : 2^i ≤ x := by
        by_contra! h
        rw [Nat.div_eq_of_lt h] at he
        omega
      split_ifs <;> first | omega | (have := f (indexB b) (by assumption); omega)

def shiftB (d t x : ℕ) := if t+1<d then adjacent t x else x

lemma ix_shift (d i : ℕ) (b : W) (hb : b.length = d) :
    indexB (exch i b) = shiftB d (min d i) (indexB b) := by
  rw [shiftB]
  split
  · rw [min_eq_right (by omega)]
    exact ix_ex i b (by omega)
  rw [exch_end _ _ (by omega)]

lemma split_step (d i : ℕ) (w : W) (hd : d ≤ 99) (hw : (body w).length = d) :
    skel (exch i w) = exch i (skel w) ∧ indexB (body (exch i w)) =
      shiftB d (min d (dest i (skel w))) (indexB (body w)) := by
  rcases split_exch i w with ⟨a,b⟩|⟨a,b,c⟩
  · exact ⟨a,by rw [b,ix_shift d _ _ hw]⟩
  exact ⟨a,by rw [b,shiftB,ite_eq_right (by omega)]⟩

lemma digit_left_small (x i k : ℕ) (h : i < k) : digit (x * 79228162514264337593543950336^k) i = 0 := by
  have e : k = (i+1)+(k-(i+1)) := by omega
  conv_lhs => rw [e,pow_add,pow_succ,mul_comm (79228162514264337593543950336^i)]
  rw [show x * (79228162514264337593543950336 * 79228162514264337593543950336 ^ i * 79228162514264337593543950336 ^ (k-(i+1))) =
    (x * 79228162514264337593543950336 ^ (k-(i+1)) * 79228162514264337593543950336) * 79228162514264337593543950336^i by ring]
  conv_lhs => arg 2; rw [←zero_add i]
  rw [digit_left]
  simp [digit]

lemma shifted_bound (x k : ℕ) (hx : ∀ i, digit x i ≤ top) (i : ℕ) :
    digit (x*79228162514264337593543950336^k) i ≤ top := by
  by_cases h : i < k
  · rw [digit_left_small _ _ _ h]; decide
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [e,add_comm k,digit_left]
  exact hx _


structure Job where
  swapAt : ℕ
  right : ℕ
  left : ℕ
  mask : ℕ

def okMask (i : ℕ) (j : Job) : Bool :=
  digit j.mask i == 0 || (digit j.mask i == radix-1 && decide (j.left ≤ j.right+i))

def jobsAt (i : ℕ) (l : List Job) : List (ℕ × ℕ) :=
  ((l.filter fun j => digit j.mask i != 0).map fun j => (j.right+i-j.left,j.swapAt))

def needs (d : ℕ) (s : W) : List (ℕ × ℕ) :=
  (slot s,d) :: (List.range (d+1)).map fun i => (slot (exch i s),min d (dest i s))

def audit (d g : ℕ) (l : List Job) (s : W) : Bool :=
  decide (slot s < 625) && digit g (slot s) == fence &&
    l.all (okMask (slot s)) && (jobsAt (slot s) l).isPerm (needs d s)

def jobOp (d : ℕ) (X : ℕ → ℕ) (x : ℕ) (j : Job) : ℕ :=
  ((X (shiftB d j.swapAt x)) * radix^j.left / radix^j.right) &&& j.mask

def work (d : ℕ) (X : ℕ → ℕ) (x : ℕ) (l : List Job) : ℕ :=
  (l.map (jobOp d X x)).sum

def readSlot (d : ℕ) (X : ℕ → ℕ) (x : ℕ) (e : ℕ × ℕ) : ℕ :=
  digit (X (shiftB d e.2 x)) e.1

lemma work_bound (d : ℕ) (X : ℕ → ℕ) (x : ℕ) (l : List Job)
    (hx : ∀ x i, digit (X x) i ≤ top) (hl : l.length * top < fence) (i : ℕ) :
    digit (work d X x l) i =
      (l.map (fun j => digit (jobOp d X x j) i)).sum ∧ digit (work d X x l) i < fence := by
  have hh : ∀ v ∈ l.map (jobOp d X x), ∀ i, digit v i ≤ top := by
    intro v hv a
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rw [jobOp,digit_and,digit_right]
    exact Nat.and_le_left.trans (shifted_bound _ _ (hx _) _)
  have h := digit_sum _ top hh (by simp only [List.length_map];exact hl.trans (by decide)) i
  simp only [List.map_map,Function.comp_def,List.length_map] at h
  exact ⟨h.1,lt_of_le_of_lt h.2 hl⟩

lemma read_jobs (d : ℕ) (X : ℕ → ℕ) (x i : ℕ) (l : List Job)
    (hl : l.all (okMask i) = true) :
    (l.map (fun j => digit (jobOp d X x j) i)).sum =
    ((jobsAt i l).map (readSlot d X x)).sum := by
  induction l with
  | nil => simp [jobsAt]
  | cons j l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    specialize ih hl.2
    rw [List.map_cons,List.sum_cons,ih,jobOp,digit_and,digit_right]
    have e := hl.1
    simp only [okMask,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    rcases e with e | ⟨e,h⟩
    · simp [jobsAt,e]
    have eq (a : ℕ) : digit (a * radix^j.left) (j.right+i) =
        digit a (j.right+i-j.left) := by
      have ht := digit_left a (j.right+i-j.left) j.left
      rw [Nat.sub_add_cancel h] at ht
      exact ht
    rw [eq,e,show radix-1 = 79228162514264337593543950335 by decide,full_digit]
    simp [jobsAt,e,readSlot,radix]

def raw (X : ℕ → ℕ) (w : W) : ℕ := digit (X (indexB (body w))) (slot (skel w))

def coeff (X : ℕ → ℕ) (w : W) : ℤ := (raw X w : ℤ) - bias

lemma at_slot {d g : ℕ} {l : List Job} {X : ℕ → ℕ}
    (hx : ∀ x i, digit (X x) i ≤ top) (hl : l.length * top < fence) (hd : d ≤ 99)
    (w : W) (hw : (body w).length = d) (ha : audit d g l (skel w) = true) :
    digit (work d X (indexB (body w)) l) (slot (skel w)) = points (raw X) w (d+1) := by
  simp only [audit,Bool.and_eq_true,List.isPerm_iff] at ha
  rw [(work_bound _ _ _ _ hx hl _).1,read_jobs _ _ _ _ _ ha.1.2,
    (ha.2.map (readSlot d X (indexB (body w)))).sum_eq]
  rw [needs,points,List.map_cons,List.sum_cons,List.map_map]
  congr 1
  · simp [readSlot,shiftB,raw]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  obtain ⟨e,f⟩ := split_step d i w hd hw
  simp only [Function.comp_apply,raw,e,f,readSlot]

lemma valued (d : ℕ) (X : ℕ → ℕ) (w : W) :
    action (d+1) w (coeff X) =
      (points (raw X) w (d+1) : ℤ) - ((d:ℤ)+2)*bias := by
  rw [point_action]
  simp only [action,coeff,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma test_work {d g : ℕ} {l : List Job} {X : ℕ → ℕ}
    (hx : ∀ x i, digit (X x) i ≤ top) (hl : l.length * top < fence) (hd : d ≤ 99)
    (w : W) (hw : (body w).length = d) (ha : audit d g l (skel w) = true)
    (hh : above (work d X (indexB (body w)) l) ((d+2)*bias) g = true) :
    0 ≤ action (d+1) w (coeff X) := by
  have e := at_slot hx hl hd _ hw ha
  simp only [audit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  have he := above_ok (fun i => (work_bound _ _ _ _ hx hl i).2)
    (by unfold bias fence;omega) ha.1.1.1 ha.1.1.2 hh
  rw [e] at he
  rw [valued,sub_nonneg]
  exact_mod_cast he

lemma test_root {d g L : ℕ} {l : List Job} {X : ℕ → ℕ}
    (hx : ∀ x i, digit (X x) i ≤ top) (hl : l.length * top < fence) (hd : d ≤ 99)
    (w : W) (hw : (body w).length = d) (ha : audit d g l (skel w) = true)
    (h : L+(d+2)*bias ≤ digit (work d X (indexB (body w)) l) (slot (skel w))) :
    (L:ℤ) ≤ action (d+1) w (coeff X) := by
  rw [valued,le_sub_iff_add_le]
  rw [at_slot hx hl hd w hw ha] at h
  exact_mod_cast h

inductive Table where
  | nil
  | node (k v : ℕ) (l r : Table)

def Table.look (x : ℕ) : Table → Option ℕ
  | nil => none
  | node k v l r => if x == k then some v else if x < k then l.look x else r.look x

def Table.get (t : Table) (x : ℕ) : ℕ := (t.look x).getD zeroRow

def Table.keys : Table → List ℕ
  | nil => []
  | node k _ l r => k :: (l.keys ++ r.keys)

def Table.good (f : ℕ → Bool) : Table → Bool
  | nil => true
  | node k _ l r => f k && l.good f && r.good f

def Table.ordered : ℕ → ℕ → Table → Bool
  | _,_,nil => true
  | a,b,node k _ l r =>
    decide (a ≤ k ∧ k < b) && l.ordered a k && r.ordered (k+1) b

lemma Table.every {f : ℕ → Bool} {t : Table} (h : t.good f = true) :
    ∀ x ∈ t.keys, f x = true := by
  induction t with
  | nil => simp [keys]
  | node k v l r hl hr =>
    simp only [good,Bool.and_eq_true] at h
    intro x hx
    simp only [keys,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|a|b
    · exact h.1.1
    · exact hl h.1.2 x a
    exact hr h.2 x b

lemma Table.in_keys {t : Table} {x : ℕ} (h : (t.look x).isSome = true) :
    x ∈ t.keys := by
  induction t with
  | nil => simp [look] at h
  | node k v l r hl hr =>
    simp only [keys,List.mem_cons,List.mem_append]
    rw [look] at h
    split at h
    · exact Or.inl (by simpa using ‹(x == k) = true›)
    split at h
    · exact Or.inr (Or.inl (hl h))
    exact Or.inr (Or.inr (hr h))

lemma Table.miss {t : Table} {x : ℕ} (h : x ∉ t.keys) :
    t.get x = zeroRow := by
  rw [get]
  cases he : t.look x with
  | none => rfl
  | some v => exact (h (in_keys (by simp [he]))).elim

lemma Table.sorted {t : Table} {a b : ℕ} (h : t.ordered a b = true) :
    t.keys.Nodup ∧ ∀ x ∈ t.keys, a ≤ x ∧ x < b := by
  induction t generalizing a b with
  | nil => simp [keys]
  | node k v l r hl hr =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    specialize hl h.1.2
    specialize hr h.2
    simp only [keys,List.nodup_cons,List.mem_append]
    constructor
    · constructor
      · rintro (e|e)
        · exact (lt_irrefl _ (hl.2 _ e).2)
        have := (hr.2 _ e).1
        omega
      apply List.Nodup.append hl.1 hr.1
      rw [List.disjoint_iff_ne]
      intro x hx y hy
      have := hl.2 x hx
      have := hr.2 y hy
      omega
    intro x hx
    simp only [List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|e|e
    · exact h.1.1
    · have := hl.2 _ e
      omega
    have := hr.2 _ e
    omega

def decodeB : ℕ → ℕ → W
  | 0,_ => []
  | d+1,x => (if x % 2=1 then 0 else 1) :: decodeB d (x/2)

lemma uncode (w : W) (h : w.count 2 = 0) : decodeB w.length (indexB w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    fin_cases a <;> simp [indexB,decodeB] at h ⊢
    · rw [show (1+2*indexB w)/2=indexB w by omega]
      exact ih h
    exact ih h

def validB (a x : ℕ) : Bool :=
  let b := decodeB (2*a) x
  indexB b == x && b.length == 2*a && b.count 0 == a &&
    b.count 1 == a && b.count 2 == 0

def outer (d g : ℕ) (t : Table) (x : ℕ) : Bool :=
  above (t.get x) bias g ||
  (List.range d).all fun i => (t.look (shiftB d i x)).isSome

def accepts (a g : ℕ) (l : List Job) (t : Table) (x : ℕ) : Bool :=
  validB a x && bounded (t.get x) top && outer (2*a) g t x &&
    above (work (2*a) t.get x l) ((2*a+2)*bias) g

lemma get_small {t : Table} {a g : ℕ} {l : List Job}
    (h : t.good (accepts a g l t) = true) (x i : ℕ) :
    digit (t.get x) i ≤ top := by
  by_cases hx : x ∈ t.keys
  · have e := Table.every h _ hx
    simp only [accepts,Bool.and_eq_true] at e
    exact capped e.1.1.2 (by decide) i
  rw [Table.miss hx,zeroRow,rep_eq]
  exact (stripe_digits bias (by decide) _ _).trans (by decide)

def metal (a : ℕ) := List.ofFn (tag (n:=2*a+1) (a+1))
def frames (a : ℕ) := rows (2*a+2) (2*a) 0 2
def plain (a : ℕ) := rows (2*a) a a 0

def pair (w : W) := (body w,skel w)

lemma pair_inj : Injective pair := by
  intro v w h
  obtain ⟨f,e⟩ := Prod.mk.inj h
  clear h
  induction v generalizing w with
  | nil =>
    cases w
    · rfl
    · simp [skel] at e
  | cons a v ih =>
    cases w with
    | nil => simp [skel] at e
    | cons b w =>
      fin_cases a <;> fin_cases b <;>
        simp [skel,body] at e f ⊢ <;> exact ih f e

def tally : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c => if a+b+c=0 then 1 else 0
  | n+1,a,b,c =>
      (if a=0 then 0 else tally n (a-1) b c) +
      (if b=0 then 0 else tally n a (b-1) c) +
      (if c=0 then 0 else tally n a b (c-1))

lemma size_rows (n a b c : ℕ) : (rows n a b c).length = tally n a b c := by
  induction n generalizing a b c with
  | zero => rw [rows,tally]; split <;> rfl
  | succ n ih => simp only [rows,tally,List.length_append,color,apply_ite List.length,
      List.length_nil,List.length_map,ih]


def fits (a : ℕ) : Bool :=
  let u := metal a
  let s := skel u
  let b := body u
  decide (s.length = 2*a+2 ∧ s.count 0 = 2*a ∧ s.count 1 = 0 ∧ s.count 2 = 2 ∧
    b.length = 2*a ∧ b.count 0 = a ∧ b.count 1 = a ∧ b.count 2 = 0 ∧
    tally u.length (u.count 0) (u.count 1) (u.count 2) =
      tally (2*a+2) (2*a) 0 2 * tally (2*a) a a 0)

lemma pair_mem {a : ℕ} (h : fits a = true) (w : W)
    (hw : w ∈ orbit (metal a)) : skel w ∈ frames a ∧ body w ∈ plain a := by
  have p := (orbit_iff _ _).mp hw
  have h1 : (skel w).Perm (skel (metal a)) := p.map _
  have h2 : (body w).Perm (body (metal a)) := p.filter _
  rw [frames,plain,rows_mem,rows_mem]
  simp only [fits,decide_eq_true_eq] at h
  rw [h1.length_eq,h1.count_eq,h1.count_eq,h1.count_eq,
    h2.length_eq,h2.count_eq,h2.count_eq,h2.count_eq]
  tauto

lemma pair_perm {a : ℕ} (h : fits a = true) :
    ((orbit (metal a)).map pair).Perm (plain a ×ˢ frames a) := by
  apply List.Subperm.perm_of_length_le
  · apply List.Nodup.subperm ((rows_nd _ _ _ _).map pair_inj)
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact List.mem_product.mpr (pair_mem h _ hw).symm
  rw [List.length_map,List.length_product,orbit,frames,plain,size_rows,size_rows,size_rows]
  simp only [fits,decide_eq_true_eq] at h
  rw [Nat.mul_comm]
  exact h.2.2.2.2.2.2.2.2.ge

lemma frame_len {a : ℕ} {b : W} (h : b ∈ plain a) : b.length = 2*a :=
  ((rows_mem _ _ _ _ _).mp h).1

lemma away {a g : ℕ} {l : List Job} {t : Table} (hd : 2*a ≤ 99)
    (ht : t.good (accepts a g l t) = true)
    (w : W) (hb : (body w).length = 2*a) (ha : audit (2*a) g l (skel w) = true)
    (i : ℕ) (hn : indexB (body (exch i w)) ∉ t.keys) : 0 ≤ coeff t.get w := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  rw [coeff,raw,sub_nonneg]
  by_cases hx : indexB (body w) ∈ t.keys
  · have e := Table.every ht _ hx
    simp only [accepts,Bool.and_eq_true,outer,Bool.or_eq_true] at e
    rcases e.1.2 with ok|nbr
    · have bound' (j : ℕ) := (get_small ht (indexB (body w)) j).trans_lt (show top < fence by decide)
      exact_mod_cast above_ok bound' (by decide) ha.1.1.1 ha.1.1.2 ok
    let r := min (2*a) (dest i (skel w))
    rw [(split_step (2*a) i w hd hb).2] at hn
    by_cases hr : r < 2*a
    · exact (hn (Table.in_keys (List.all_eq_true.mp nbr r (List.mem_range.mpr hr)))).elim
    have he : ¬min (2*a) (dest i (skel w))+1 < 2*a := by unfold r at hr;omega
    rw [shiftB,ite_eq_right he] at hn
    exact (hn hx).elim
  rw [Table.miss hx,zero_at _ ha.1.1.1]

lemma row_ok {a g : ℕ} {l : List Job} {t : Table} (hd : 2*a ≤ 99)
    (ht : t.good (accepts a g l t) = true)
    (hf : fits a = true) (hl : l.length*top < fence)
    (hm : (frames a).all (audit (2*a) g l) = true)
    (w : W) (hw : w ∈ orbit (metal a)) : 0 ≤ action (2*a+1) w (coeff t.get) := by
  obtain ⟨hs,hb⟩ := pair_mem hf w hw
  have ha := List.all_eq_true.mp hm _ hs
  by_cases hx : indexB (body w) ∈ t.keys
  · have e := Table.every ht _ hx
    simp only [accepts,Bool.and_eq_true] at e
    exact test_work (get_small ht) hl hd _ (frame_len hb) ha e.2
  apply add_nonneg
  · simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at ha
    rw [coeff,raw,Table.miss hx,zero_at _ ha.1.1.1,sub_self]
  apply sum_nonneg
  intro i _
  have he : exch i.val w ∈ orbit (metal a) :=
    (orbit_iff _ _).mpr ((exch_perm _ _).trans ((orbit_iff _ _).mp hw))
  obtain ⟨s',b'⟩ := pair_mem hf _ he
  exact away hd ht _ (frame_len b') (List.all_eq_true.mp hm _ s') i.val (by rw [exch_twice];exact hx)

def mirror (a : ℕ) := ((frames a).map fun s => radix^(625-slot s)).sum

def fee (a v : ℕ) : ℤ :=
  (digit (v*mirror a) 625 : ℤ) - ((frames a).length:ℤ)*bias

lemma fee_ok {a v : ℕ} (hc : (frames a).length*top < radix)
    (he : ∀ s ∈ frames a, slot s < 625)
    (hv : ∀ i, digit v i ≤ top) :
    fee a v = ((frames a).map (fun s => (digit v (slot s) : ℤ)-bias)).sum := by
  let z := (frames a).map fun s => v * radix^(625-slot s)
  have hL : z.length*top < radix := by simpa [z] using hc
  have hz (u : ℕ) (hu : u ∈ z) (i : ℕ) : digit u i ≤ top := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
    exact shifted_bound _ _ hv i
  have hm : digit (v * mirror a) 625 = ((frames a).map fun s => digit v (slot s)).sum := by
    rw [mirror,←List.sum_map_mul_left,(digit_sum z top hz hL _).1]
    simp only [z,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    simpa only [Nat.add_sub_of_le (he s hs).le] using digit_left v (slot s) (625-slot s)
  rw [fee,hm]
  generalize frames a = l
  clear hm hz hL z hv he hc
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,←ih,List.length_cons]
    push_cast
    ring

lemma index_mem {a x : ℕ} (h : validB a x = true) : x ∈ (plain a).map indexB := by
  simp only [validB,Bool.and_eq_true,beq_iff_eq] at h
  exact List.mem_map.mpr ⟨decodeB (2*a) x,(rows_mem _ _ _ _ _).mpr
    ⟨h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩,h.1.1.1.1⟩

lemma index_unique (a : ℕ) : ((plain a).map indexB).Nodup := by
  apply List.Nodup.map_on _ (rows_nd _ _ _ _)
  intro v hv w hw e
  rw [rows_mem] at hv hw
  have h := uncode v hv.2.2.2
  rw [hv.1,e,←hw.1,uncode w hw.2.2.2] at h
  exact h.symm

def bill (a : ℕ) (t : Table) (x : ℕ) : ℤ := fee a (t.get x)

def charge (f : ℕ → ℤ) : Table → ℤ
  | .nil => 0
  | .node x _ l r => f x + (charge f l + charge f r)

lemma charge_val (f : ℕ → ℤ) (u : Table) :
    charge f u = (u.keys.map f).sum := by
  induction u <;> simp [charge,Table.keys, *]

def tallyBill (a : ℕ) (t : Table) := charge (bill a t)

lemma sum_grid (l k : List W) (f : W × W → ℤ) :
    ((l ×ˢ k).map f).sum =
      (l.map fun a => (k.map (fun b => f (a,b))).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      ih,List.map_cons,List.sum_cons]


lemma grand {a g : ℕ} {l : List Job} {t : Table}
    (ht : t.good (accepts a g l t) = true) (ho : t.ordered 0 (2^(2*a)) = true)
    (_hf : fits a = true) (hm : (frames a).all (audit (2*a) g l) = true)
    (hc : (frames a).length * top < radix) :
    (((plain a).map indexB).map (bill a t)).sum = tallyBill a t t := by
  have hb (s : W) (hs : s ∈ frames a) : slot s < 625 := by
    have hh := List.all_eq_true.mp hm _ hs
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1.1
  rw [tallyBill,charge_val,←List.sum_toFinset _ (Table.sorted ho).1,
    ←List.sum_toFinset _ (index_unique a)]
  apply Eq.symm
  apply sum_subset
  · intro x hx
    rw [List.mem_toFinset] at hx ⊢
    have h := Table.every ht _ hx
    simp only [accepts,Bool.and_eq_true] at h
    exact index_mem h.1.1.1
  intro x _ hx
  rw [List.mem_toFinset] at hx
  rw [bill,fee_ok hc hb (get_small ht x),Table.miss hx]
  have ha : ((frames a).map fun s => (digit zeroRow (slot s):ℤ)-bias) =
      (frames a).map (fun _ => (0:ℤ)) := by
    apply List.map_congr_left
    intro s hs
    rw [zero_at _ (hb _ hs),sub_self]
  rw [ha]
  simp

lemma rearrange {a : ℕ} (hf : fits a = true)
    (F : W → ℤ) (f : W × W → ℤ) (J : ℕ → ℤ)
    (h : ∀ w, F w = f (pair w))
    (h' : ∀ b : W, J (indexB b) = ((frames a).map fun s => f (b,s)).sum) :
    (∑ w ∈ (orbit (metal a)).toFinset, F w) =
      (((plain a).map indexB).map J).sum := by
  have h1 := ((pair_perm hf).map f).sum_eq
  rw [List.map_map,sum_grid] at h1
  rw [List.sum_toFinset _ (show (orbit (metal a)).Nodup from rows_nd _ _ _ _)]
  have he : F = f ∘ pair := funext h
  rw [he,h1,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun b _ => (h' b).symm

lemma total {a g : ℕ} {l : List Job} {t : Table}
    (ht : t.good (accepts a g l t) = true) (ho : t.ordered 0 (2^(2*a)) = true)
    (hf : fits a = true) (hm : (frames a).all (audit (2*a) g l) = true)
    (hc : (frames a).length * top < radix) :
    (∑ w ∈ (orbit (metal a)).toFinset, coeff t.get w) = tallyBill a t t := by
  have hb (s : W) (hs : s ∈ frames a) : slot s < 625 := by
    have hh := List.all_eq_true.mp hm _ hs
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1.1
  let f (z : W × W) : ℤ := (digit (t.get (indexB z.1)) (slot z.2) : ℤ) - bias
  rw [←grand ht ho hf hm hc]
  refine rearrange hf _ f _ (fun _ => rfl) ?_
  exact fun b => fee_ok hc hb (get_small ht (indexB b))

def base (a : ℕ) := (List.replicate a (0:Fin 3)) ++ [2,2] ++ List.replicate a 1

def entry (a L : ℕ) (l : List Job) (t : Table) : Bool :=
  decide (L + (2*a+2)*bias ≤
    digit (work (2*a) t.get (indexB (body (base a))) l) (slot (skel (base a))))

def initial (a : ℕ) : Bool :=
  let u := metal a
  let v := base a
  decide (v.length = u.length ∧ v.count 0 = u.count 0 ∧
    v.count 1 = u.count 1 ∧ v.count 2 = u.count 2)

theorem conclude (a g L D k : ℕ) (l : List Job) (t : Table)
    (ha : 2 ≤ a ∧ 2*a ≤ 99)
    (hk : (2*a+2)*k < a.factorial^2*2)
    (he : a.factorial^2*2*D < L*(k+1))
    (hl : l.length*top < fence)
    (hc : (frames a).length*top < radix)
    (hf : fits a = true)
    (hi : initial a = true)
    (hm : (frames a).all (audit (2*a) g l) = true)
    (ho : t.ordered 0 (2^(2*a)) = true)
    (ht : t.good (accepts a g l t) = true)
    (hs : tallyBill a t t ≤ D)
    (hr : entry a L l t = true)
    {C : Finset (G (2*a+1))} (h : Cover C) : False := by
  have hv : base a ∈ orbit (metal a) := by
    rw [orbit,rows_mem]
    simpa only [initial,decide_eq_true_eq] using hi
  have hh : vol (n:=2*a+1) (tag (a+1)) ∣ a.factorial^2*2 :=
    tag_factor (p:=a+1) (by omega) (by omega)
  obtain ⟨hs',hb'⟩ := pair_mem hf _ hv
  refine impossible_dual h _ _ L D _ k _ hv hh hk (row_ok ha.2 ht hf hl hm) ?_ ?_ he
  · exact test_root (get_small ht) hl ha.2 _ (frame_len hb') (List.all_eq_true.mp hm _ hs')
      (of_decide_eq_true hr)
  rw [show List.ofFn (tag (n:=2*a+1) (a+1)) = metal a from rfl,total ht ho hf hm hc]
  exact hs

def widen (w k x : ℕ) : ℕ :=
  let m := ((radix^1024-1)/(radix^(k+k)-1)) * (2^(k*w)-1)*2^(k*w)
  let u := x &&& m
  x-u + u*2^((96-w)*k)

def fanout (w v : ℕ) : ℕ :=
  let v := widen w 512 v
  let v := widen w 256 v
  let v := widen w 128 v
  let v := widen w 64 v
  let v := widen w 32 v
  let v := widen w 16 v
  let v := widen w 8 v
  let v := widen w 4 v
  let v := widen w 2 v
  let v := widen w 1 v
  v

def spread (w first len v : ℕ) : ℕ :=
  zeroRow + fanout w v*radix^first - (2^(w-1)*((radix^len-1)/(radix-1)))*radix^first

def passes (a g : ℕ) (l : List Job) (t u : Table) (r : ℤ) : Bool :=
  u.good (accepts a g l t) && (tallyBill a t u == r)

lemma attach {a g k v : ℕ} {l : List Job} {t left right : Table} {p q r z : ℤ}
    (h1 : passes a g l t left p = true)
    (h2 : passes a g l t right q = true)
    (h0 : passes a g l t (.node k v .nil .nil) r = true)
    (hz : r+(p+q) = z) :
    passes a g l t (.node k v left right) z = true := by
  simp only [passes,Bool.and_eq_true,tallyBill,Table.good,charge,beq_iff_eq,
    and_true,add_zero] at h1 h2 h0 ⊢
  exact ⟨⟨⟨h0.1,h1.1⟩,h2.1⟩,by rw [h0.2,h1.2,h2.2,hz]⟩

lemma concluded (a g L D k : ℕ) (l : List Job) (t : Table)
    (ha : 2 ≤ a ∧ 2*a ≤ 99)
    (hk : (2*a+2)*k < a.factorial^2*2)
    (he : a.factorial^2*2*D < L*(k+1))
    (hl : l.length*top < fence)
    (hc : (frames a).length*top < radix)
    (hf : fits a = true)
    (hi : initial a = true)
    (hm : (frames a).all (audit (2*a) g l) = true)
    (ho : t.ordered 0 (2^(2*a)) = true)
    (ht : passes a g l t t D = true)
    (hr : entry a L l t = true)
    {C : Finset (G (2*a+1))} (h : Cover C) : False := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq] at ht
  exact conclude a g L D k l t ha hk he hl hc hf hi hm ho ht.1 ht.2.le hr h
end Weights
end
end Kendall
