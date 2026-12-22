import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.SmallTable
import Conjectures.Goldbach.ZwsAllSpectral.Small0
import Conjectures.Goldbach.ZwsAllSpectral.Small1
import Conjectures.Goldbach.ZwsAllSpectral.Small2

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Research.ZwsFinite.SieveTest -/
section
namespace ChenBlocks
def stripe (d k : ℕ) : ℕ := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
def length : ℕ := 907501
def width : ℕ := 21
def top : ℕ := 1048576
def flag (n : ℕ) := stripe (2 * width) n
def full : ℕ := stripe width length
def erased : List ℕ → ℕ
  | [] => 0
  | d :: ds => (stripe (width * d) (length / d + 1) <<< (2 * width * d)) ||| erased ds
def candidates : List ℕ :=
  ((List.range 951).map (· + 2)).filter fun d =>
    d ≤ 7 || (d % 2 != 0 && d % 3 != 0 && d % 5 != 0 && d % 7 != 0)
def primes : ℕ := full &&& (full ^^^ erased candidates)
def page (a : ℕ) : ℕ := (primes >>> (width * a)) <<< (width * a)
def grid (l u : ℕ) : ℕ := flag ((u-l)/2 + 1) <<< (width*l)
def test (l u a k : ℕ) : Bool :=
  let s := page a
  let t := grid l u
  (((s*s+(top-k)*t) &&& (top*t)) == (top*t))
def check : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | l, [] => decide (1210000 < l)
  | l, (u, a, k) :: rs =>
    decide (u % 2 = 0 ∧ u ≤ 1210000 ∧ 2 ≤ a ∧ u ≤ 4*a ∧ k ≤ top ∧ u+360 < 360*k) &&
      test l u a k && check (u+2) rs
def blocks : List (ℕ × ℕ × ℕ) :=
  [(123002, 30751, 343),
   (151294, 37824, 422),
   (186094, 46524, 518),
   (228898, 57225, 637),
   (270102, 67526, 752),
   (318722, 79681, 887),
   (376094, 94024, 1046),
   (443792, 110948, 1234),
   (523676, 130919, 1456),
   (591756, 147939, 1645),
   (668686, 167172, 1859),
   (755616, 188904, 2100),
   (853848, 213462, 2373),
   (947772, 236943, 2634),
   (1052028, 263007, 2924),
   (1167752, 291938, 3245),
   (1210000, 302500, 3363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem checked : check 100002 blocks = true := by decide +kernel
end ChenBlocks
end

/- Research.ZwsFinite.Digits -/
section
namespace ChenBlocks
open Finset
def pack (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, 2^(w*i)*f i
theorem pack_succ (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = 2^w * pack w n (fun i => f (i+1)) + f 0 := by
  simp only [pack, sum_range_succ', Nat.mul_zero, pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ, Nat.add_comm, pow_add, Nat.mul_assoc]
theorem pack_bit {w n j : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w)
    (i : ℕ) (hi : i < n) (hj : j < w) :
    (pack w n f).testBit (w*i+j) = (f i).testBit j := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ, ite_eq_right (by omega),
        show w*i+w+j-w=w*i+j by omega]
      exact ih (fun k => f (k+1)) (fun k => hf (k+1)) i (by omega)
theorem pack_add (w n v : ℕ) (f g : ℕ → ℕ) :
    pack w n f + v * pack w n g = pack w n (fun i => f i + v * g i) := by
  simp only [pack, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem unit_bit {w : ℕ} (hw : 0 < w) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (k : ℕ) : (pack w n f).testBit k = true ↔ ∃ i < n, f i = 1 ∧ k = w*i := by
  induction n generalizing k f with
  | zero => simp [pack]
  | succ n ih =>
    have low (j : ℕ) : (f 0).testBit j = true ↔ f 0 = 1 ∧ j = 0 := by
      rcases Nat.eq_zero_or_pos (f 0) with h | h
      · simp [h]
      · have hh : f 0 = 1 := by have := hf 0; omega
        simp [hh]
        change (2^0 : ℕ).testBit j = true ↔ j = 0
        rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    have hf0 := lt_of_le_of_lt (hf 0) (Nat.one_lt_two_pow hw.ne')
    rw [pack_succ,Nat.testBit_two_pow_mul_add _ hf0]
    split
    · rename_i h
      rw [low]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨0, Nat.zero_lt_succ _, h₁, by simpa using h₂⟩
      · rintro ⟨i, -, h₁,rfl⟩
        have : i = 0 := by
          by_contra! hn
          have := Nat.mul_le_mul_left w (show 1 ≤ i by omega)
          omega
        subst i
        exact ⟨h₁, by simp⟩
    · rename_i h
      rw [ih (fun i => f (i+1)) (fun i => hf (i+1))]
      constructor
      · rintro ⟨i, hi, hf', he⟩
        exact ⟨i+1,by omega,hf',by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨i, hi, hf', rfl⟩
        cases i with
        | zero => simp at h; omega
        | succ i => exact ⟨i,by omega,hf',by rw [Nat.mul_succ]; omega⟩
theorem stripe_eq_pack {w : ℕ} (hw : 0 < w) (n : ℕ) :
    stripe w n = pack w n (fun _ => 1) := by
  have hpos := Nat.one_lt_two_pow hw.ne'
  simp only [stripe, Nat.shiftLeft_eq, Nat.one_mul, pow_mul, pack, Nat.mul_one]
  rw [← geom_sum_mul_of_one_le hpos.le n]
  exact Nat.mul_div_cancel _ (by omega)
theorem stripe_bits {w : ℕ} (hw : 0 < w) (n k : ℕ) :
    (stripe w n).testBit k = true ↔ ∃ i < n, k = w*i := by
  rw [stripe_eq_pack hw, unit_bit hw _ _ (fun _ => le_rfl)]
  simp
end ChenBlocks
end

/- Research.ZwsFinite.Strike -/
section
namespace ChenBlocks
open Finset
theorem prime_candidate {d : ℕ} (hp : d.Prime) (h : d ≤ 952) : d ∈ candidates := by
  have h2 := hp.two_le
  have hdiv (p : ℕ) (hp1 : 1 < p) (hp7 : p ≤ 7) (hd : 7 < d) : d % p ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with hh | hh <;> omega
  simp only [candidates, List.mem_filter, List.mem_map, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨d-2, by omega, by omega⟩, ?_⟩
  by_cases hd : d ≤ 7
  · exact Or.inl hd
  · exact Or.inr ⟨⟨⟨hdiv 2 (by decide) (by decide) (by omega),
      hdiv 3 (by decide) (by decide) (by omega)⟩,
      hdiv 5 (by decide) (by decide) (by omega)⟩,
      hdiv 7 (by decide) (by decide) (by omega)⟩
theorem erased_bit {n d : ℕ} (hd : 0 < d) (hn : n < length) (hdn : d ∣ n)
    (hlt : d < n) (ds : List ℕ) (hm : d ∈ ds) :
    (erased ds).testBit (width*n) = true := by
  induction ds with
  | nil => simp at hm
  | cons a ds ih =>
    rw [erased, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      left
      have hv := Nat.mul_div_cancel' hdn
      have ha : 2 ≤ n / d := by
        by_contra! h
        have := Nat.mul_le_mul_left d (show n/d ≤ 1 by omega)
        rw [hv,Nat.mul_one] at this
        omega
      have hb := Nat.mul_le_mul_left d ha
      rw [hv, Nat.mul_comm d 2] at hb
      have hw := Nat.mul_le_mul_left width hb
      rw [show width * (2*d) = 2*width*d by ring] at hw
      rw [Nat.testBit_shiftLeft, decide_eq_true hw, Bool.true_and,
        stripe_bits (by unfold width; positivity)]
      refine ⟨n / d - 2, ?_, ?_⟩
      · have := Nat.div_le_div_right (c:=d) hn.le
        omega
      · rw [Nat.mul_sub, Nat.mul_assoc width d (n/d), hv]
        congr 1
        ring
    · exact Or.inr (ih hm)
theorem slot_prime {n : ℕ} (hn : n < length) (h2 : 2 ≤ n)
    (hb : primes.testBit (width*n) = true) : n.Prime := by
  by_contra hc
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hp2 := hp.two_le
  have hle : n.minFac ≤ 952 := by
    unfold length at hn
    by_contra! h
    nlinarith
  have hm : n.minFac < n := by nlinarith
  have hx := erased_bit hp.pos hn (Nat.minFac_dvd n) hm _ (prime_candidate hp hle)
  rw [primes, Nat.testBit_and, Nat.testBit_xor, hx, Bool.and_eq_true] at hb
  rw [hb.1] at hb
  contradiction
def support (a : ℕ) : Finset ℕ :=
  (range length).filter fun i => a ≤ i ∧ primes.testBit (width*i) = true
theorem mem_support {n a : ℕ} (h : n ∈ support a) (ha : 2 ≤ a) :
    a ≤ n ∧ n.Prime := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp h
  exact ⟨h₂, slot_prime (mem_range.mp h₁) (by omega) h₃⟩
theorem page_bits (a k : ℕ) :
    (page a).testBit k = true ↔ ∃ i ∈ support a, k = width*i := by
  rw [page, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hle,hb⟩
    rw [Nat.add_sub_of_le hle] at hb
    have hs : full.testBit k = true := by
      rw [primes,Nat.testBit_and,Bool.and_eq_true] at hb
      exact hb.1
    obtain ⟨i, hi, rfl⟩ := (stripe_bits (w:=width) (by decide) length k).mp hs
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,
      (Nat.le_of_mul_le_mul_left hle (by decide : 0 < width)),hb⟩,rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    have hw := Nat.mul_le_mul_left width ha
    exact ⟨hw, by rw [Nat.add_sub_of_le hw]; exact hb⟩
private theorem keep {s t : Finset ℕ} (h : s ⊆ t) : t.filter (· ∈ s) = s := by
  ext i
  simp only [mem_filter]
  exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
theorem page_sum (a : ℕ) : page a = ∑ i ∈ support a, (2:ℕ)^(width*i) := by
  let f := fun i : ℕ => if i ∈ support a then 1 else 0
  have hf (i) : f i ≤ 1 := by dsimp [f]; split <;> omega
  have e : page a = pack width length f := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [page_bits, unit_bit (by decide : 0 < width) _ _ hf]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,mem_range.mp (mem_filter.mp hi).1, by simp [f,hi], rfl⟩
    · rintro ⟨i,_,hi,rfl⟩
      exact ⟨i,by simpa [f] using hi,rfl⟩
  rw [e, pack]
  simp only [f, mul_ite, Nat.mul_one, Nat.mul_zero, ← sum_filter]
  rw [keep (show support a ⊆ range length from filter_subset _ _)]
end ChenBlocks
end

/- Research.ZwsFinite.Square -/
section
namespace ChenBlocks
open Finset
def pairs (s : Finset ℕ) (n : ℕ) :=
  (s ×ˢ s).filter fun z => z.1 + z.2 = n
theorem fst_inj (s : Finset ℕ) (n : ℕ) :
    Set.InjOn Prod.fst (pairs s n : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ h₁ ⟨r,t⟩ h₂ he
  have h₁ := (mem_filter.mp h₁).2
  have h₂ := (mem_filter.mp h₂).2
  simp only [Prod.mk.injEq] at *
  exact ⟨he,by omega⟩
theorem pairs_le (s : Finset ℕ) (n : ℕ) : (pairs s n).card ≤ s.card := by
  rw [← card_image_of_injOn (fst_inj s n)]
  apply card_le_card
  intro i hi
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
  exact (mem_product.mp (mem_filter.mp hp).1).1
theorem packed_square {s : Finset ℕ} {m : ℕ} (hs : s ⊆ range m) (w : ℕ) :
    (∑ i ∈ s, 2^(w*i)) * (∑ i ∈ s, 2^(w*i)) =
      pack w (2*m) (fun n => (pairs s n).card) := by
  calc
    _ = ∑ x ∈ s ×ˢ s, (2:ℕ)^(w*(x.1+x.2)) := by
      rw [sum_product, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [mul_sum,Nat.mul_add,pow_add]
    _ = ∑ n ∈ range (2*m), ∑ x ∈ s ×ˢ s,
        if x.1+x.2 = n then (2:ℕ)^(w*n) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_product.mp hx
      have h₁ := mem_range.mp (hs h₁)
      have h₂ := mem_range.mp (hs h₂)
      have hsum : x.1 + x.2 ∈ range (2*m) := mem_range.mpr (by omega)
      simp [hsum]
    _ = _ := by
      simp only [pack,pairs,← sum_filter, sum_const, smul_eq_mul, mul_comm]
theorem page_square (a : ℕ) :
    page a * page a = pack width (2*length) (fun n => (pairs (support a) n).card) := by
  rw [page_sum, packed_square (show support a ⊆ range length from filter_subset _ _)]
def row (l u n : ℕ) : ℕ :=
  if l ≤ n ∧ n ≤ u ∧ n % 2 = 0 then 1 else 0
theorem row_le (l u n : ℕ) : row l u n ≤ 1 := by
  unfold row
  split <;> omega
theorem grid_pack {l u : ℕ} (hl : l ≤ u) (he : l % 2 = 0) (hu : u < 2*length) :
    grid l u = pack width (2*length) (row l u) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [unit_bit (by decide : 0 < width) _ _ (row_le l u),grid,flag,
    Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,stripe_bits (by decide)]
  unfold width at *
  constructor
  · rintro ⟨hk,i,hi,hs⟩
    refine ⟨l+2*i, by omega,?_,by omega⟩
    unfold row
    exact ite_eq_left (by omega)
  · rintro ⟨n,_,hr,rfl⟩
    unfold row at hr
    split at hr
    · exact ⟨by omega,(n-l)/2,by omega,by omega⟩
    · contradiction
theorem top_test {n : ℕ} (hn : n < 2^width) :
    n.testBit 20 = true ↔ top ≤ n := by
  have ht : top = 2^20 := rfl
  rw [ht]
  by_cases h : n < 2^20
  · rw [Nat.testBit_lt_two_pow h]
    exact iff_of_false (by decide) h.not_ge
  · have h' : n-2^20 < 2^20 := by unfold width at hn; omega
    conv_lhs =>
      lhs
      rw [show n = 2^20*1+(n-2^20) by omega,
        Nat.testBit_two_pow_mul_add _ h']
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    exact iff_of_true (by decide) (not_lt.mp h)
theorem pair_bound (a i : ℕ) : (pairs (support a) i).card ≤ length := by
  have hs : support a ⊆ range length := filter_subset _ _
  simpa only [card_range] using (pairs_le (support a) i).trans (card_le_card hs)
theorem test_sound {l u a k n : ℕ} (ht : test l u a k = true)
    (hk : k ≤ top) (hln : l ≤ n) (hnu : n ≤ u) (hu : u ≤ 1210000)
    (hl : l % 2 = 0) (hn : n % 2 = 0) : k ≤ (pairs (support a) n).card := by
  have hb : u < 2*length := by unfold length; omega
  have hn' : n < 2*length := by omega
  have ht' := grid_pack (show l ≤ u by omega) hl hb
  have hr : row l u n = 1 := ite_eq_left ⟨hln,hnu,hn⟩
  have hf (i) : row l u i < 2^width :=
    lt_of_le_of_lt (row_le l u i) (by decide)
  have hg : (grid l u).testBit (width*n) = true := by
    rw [ht']
    have hz := pack_bit (row l u) hf n hn' (by decide : 0 < width)
    rw [Nat.add_zero,hr] at hz
    exact hz.trans (by decide)
  have high : (top * grid l u).testBit (width*n+20) = true := by
    rw [show top = 2^20 by rfl,← Nat.mul_comm,← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
    exact hg
  simp only [test,beq_iff_eq] at ht
  have hit := congrArg (fun v : ℕ => v.testBit (width*n+20)) ht
  rw [Nat.testBit_and,high,Bool.and_true,page_square,ht',pack_add] at hit
  have hp (i) : (pairs (support a) i).card+(top-k)*row l u i < 2^width := by
    have h := pair_bound a i
    have h' := Nat.mul_le_mul_left (top-k) (row_le l u i)
    unfold length top width at *
    omega
  rw [pack_bit _ hp _ hn' (by decide),top_test (hp n),hr,Nat.mul_one] at hit
  omega
end ChenBlocks
end

/- FortGap -/
section
namespace ChenMiddle
noncomputable section
open scoped Classical
def SiteCentral : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (N : ℝ) / (74 * Real.log N ^ 2) < (R N : ℝ)
def High (K : ℕ) : Prop := ∀ N : ℕ, K ≤ N → Even N →
  (N : ℝ) / (74 * Real.log N ^ 2) < (count N : ℝ)
theorem site_exact : SiteCentral ↔ ∃ K, High K := Iff.rfl
def remaining (K : ℕ) := Finset.Ioc 50000 ((K - 1) / 2)
theorem remaining_card (K : ℕ) :
    (remaining K).card = (K - 1) / 2 - 50000 := by
  simp [remaining]
theorem remaining_mem {m K : ℕ} :
    m ∈ remaining K ↔ 100000 < 2*m ∧ 2*m < K := by
  rw [remaining, Finset.mem_Ioc]
  omega
theorem high_count {K N : ℕ} (h : High K) (hn : K ≤ N) (he : Even N) : 0 < count N := by
  have hh : (0 : ℝ) < count N := lt_of_le_of_lt (by positivity) (h N hn he)
  exact_mod_cast hh
theorem gap_exact {K : ℕ} (h : High K) :
    Positive ↔ ∀ m ∈ remaining K, 0 < count (2*m) := by
  rw [positive_iff_count]
  constructor
  · exact fun hp m hm => hp _ (remaining_mem.mp hm).1 (even_two_mul m)
  · intro hp N hN he
    rcases le_or_gt K N with hkn|hkn
    · exact high_count h hkn he
    · obtain ⟨m, hm⟩ := he
      have eq : N = 2*m := by omega
      rw [eq]
      exact hp m (remaining_mem.mpr (by omega))
theorem joint_exact {K : ℕ} (h : High K) :
    AllSpectral ∧ Positive ↔ ∀ m ∈ remaining K, 0 < count (2*m) := by
  rw [all_iff_positive, and_self, gap_exact h]
theorem close_short {K : ℕ} (h : High K) (hK : K ≤ 100002) :
    AllSpectral ∧ Positive := by
  apply (joint_exact h).mpr
  intro m hm
  obtain ⟨_, _⟩ := remaining_mem.mp hm
  omega
theorem reduce_site (h : SiteCentral) :
    ∃ K : ℕ, High K ∧ (AllSpectral ∧ Positive ↔ ∀ m ∈ remaining K, 0 < count (2*m)) := by
  obtain ⟨K, hk⟩ := site_exact.mp h
  exact ⟨K, hk, joint_exact hk⟩
theorem blocks_outside {N p : ℕ} (hn : 100000 ≤ N) (hp : p ≤ 6379) :
    p ∉ middle N ∧ N-p ∉ middle N := by
  simp only [middle, Finset.mem_filter, Finset.mem_range]
  omega
def unrestricted (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => p.Prime ∧ pair (N-p)
def exterior (N : ℕ) (T : Finset ℕ) : Finset ℕ := T.filter (fun p => p ∉ middle N)
theorem whole_count (N : ℕ) :
    (unrestricted N).card = (exterior N (unrestricted N)).card + count N := by
  have hi : ((unrestricted N).filter (fun p => p ∈ middle N)) =
      ((middle N).filter (fun p => p.Prime ∧ pair (N-p))) := by
    ext p
    simp only [unrestricted, middle, Finset.mem_filter]
    tauto
  rw [count, ← hi, exterior, add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := unrestricted N)
    (fun p => p ∈ middle N)).symm
theorem strict_surplus (N : ℕ) :
    0 < count N ↔ (exterior N (unrestricted N)).card < (unrestricted N).card := by
  have h := whole_count N
  omega
theorem quantitative_sufficient {N : ℕ} {T : Finset ℕ} {L : ℝ}
    (ht : T ⊆ unrestricted N) (hl : L < (T.card : ℝ))
    (he : ((exterior N T).card : ℝ) ≤ L) : 0 < count N := by
  by_contra h
  have ho : exterior N T = T := by
    apply Finset.filter_true_of_mem
    intro p hp hi
    exact h (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
      ⟨hi, (Finset.mem_filter.mp (ht hp)).2⟩⟩)
  rw [ho] at he
  exact (not_lt_of_ge he) hl
end
end ChenMiddle
end

/- FortBinary -/
section
namespace ChenMiddle
open Finset ChenBlocks
noncomputable section
open scoped Classical
def binary (N : ℕ) :=
  (middle N).filter fun p => p.Prime ∧ (N-p).Prime
theorem binary_count (N : ℕ) : (binary N).card ≤ count N := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hp,hq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,hp,Or.inl hq⟩
theorem pairs_binary {a N : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, a ≤ p ∧ p.Prime) (hN : N ≤ 4*a) :
    (pairs s N).card ≤ (binary N).card + 1 := by
  rw [← card_image_of_injOn (fst_inj s N)]
  refine le_trans (b := (insert (N/2) (binary N)).card)
    (card_le_card ?_) (Finset.card_insert_le _ _)
  intro p hp
  obtain ⟨⟨x,y⟩,h,he⟩ := mem_image.mp hp
  change x = p at he
  subst x
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  change p+y = N at ht
  have hm' : (p,y) ∈ s ×ˢ s := hm
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm'
  change p ∈ s at h₁
  change y ∈ s at h₂
  obtain ⟨hp,hp'⟩ := hs _ h₁
  obtain ⟨hy,hy'⟩ := hs _ h₂
  rw [mem_insert]
  rcases eq_or_ne p y with h | h
  · left; omega
  right
  have hq : (N-p).Prime := by rwa [show N - p = y by omega]
  have hc := (Nat.coprime_primes hp' hq).mpr (by omega)
  have hcp := (Nat.coprime_sub_self_right (by omega : p ≤ N)).mp hc
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, hcp⟩,
    hp', hq⟩
theorem check_binary {l N : ℕ} (rs : List (ℕ × ℕ × ℕ))
    (hc : ChenBlocks.check l rs = true) (hl : l ≤ N) (hu : N ≤ 1210000)
    (he : N % 2 = 0) (hel : l % 2 = 0) : N < 360 * (binary N).card := by
  induction rs generalizing l with
  | nil =>
    simp only [ChenBlocks.check, decide_eq_true_eq] at hc
    omega
  | cons r rs ih =>
    obtain ⟨u,a,k⟩ := r
    simp only [ChenBlocks.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hu',hm,ha,hw,hk,hb⟩,ht⟩,hr⟩ := hc
    rcases le_or_gt N u with h | h
    · have hd := test_sound ht hk hl h hm hel he
      have hf := pairs_binary (support a) (fun _ hp => mem_support hp ha) (le_trans h hw)
      omega
    · exact ih hr (by omega) (by omega)
theorem many_binary {N : ℕ} (hn : 100000 < N) (hu : N ≤ 1210000) (he : Even N) :
    N < 360 * (binary N).card := by
  have he' := Nat.even_iff.mp he
  exact check_binary _ checked (by omega) hu he' rfl
theorem log_eleven {N : ℕ} (hn : 100000 < N) : 11 < Real.log N := by
  have h : (2:ℝ)^16 ≤ (N:ℝ) := by
    exact_mod_cast (show (2:ℕ)^16 ≤ N by omega)
  have hc := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hc
  push_cast at hc
  linarith only [hc, Real.log_two_gt_d9]
theorem strong_binary {N : ℕ} (hn : 100000 < N) (hu : N ≤ 1210000) (he : Even N) :
    (N:ℝ) / (3 * Real.log N ^ 2) < ((binary N).card:ℝ) := by
  have hl := log_eleven hn
  have ht : (360:ℝ) < 3 * Real.log N ^ 2 := by nlinarith
  have hc : (N:ℝ) < 360 * ((binary N).card:ℝ) := by
    exact_mod_cast many_binary hn hu he
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < 3 * Real.log N ^ 2), mul_comm]
  exact lt_of_lt_of_le hc (mul_le_mul_of_nonneg_right ht.le (by positivity))
theorem first_effective {N : ℕ} (hn : 100000 < N) (hu : N ≤ 1210000) (he : Even N) :
    (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) := by
  have hl := log_eleven hn
  refine lt_of_le_of_lt ?_ ((strong_binary hn hu he).trans_le (Nat.cast_le.mpr (binary_count N)))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [sq_nonneg (Real.log N)])
end
end ChenMiddle
end

/- FortBeyond -/
section
namespace ChenMiddle
noncomputable section
open scoped Classical
theorem verified_count {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 1210000) (he : Even N) :
    0 < count N := by
  rcases le_or_gt N 100000 with h|h
  · exact finite_count hl h he
  · have hc := binary_count N
    have hb := many_binary h hu he
    omega
theorem verified_spectral {N : ℕ} [NeZero N] (hl : 8 ≤ N)
    (hu : N ≤ 1210000) (he : Even N) : 0 < spectral N :=
  (spectral_pos_iff N).mpr (verified_count hl hu he)
theorem beyond_log {N : ℕ} (hn : 1210000 < N) : 14 < Real.log N := by
  have h : Real.exp 14 < 1210000 := by
    rw [show (14:ℝ) = (14:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 14)
      (by norm_num)
  apply (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < N)).mpr
  exact h.trans (by exact_mod_cast hn)
theorem effective_iff_high : Effective ↔ High 1210002 := by
  constructor
  · exact fun h N hN he => h N (by omega) he
  intro h N hN he
  rcases le_or_gt N 1210000 with h₁|h₁
  · exact first_effective hN h₁ he
  · exact h N (by have := Nat.even_iff.mp he; omega) he
theorem effective_of_log
    (h : ∀ N : ℕ, Even N → 14 < Real.log N →
      (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ)) :
    Effective ∧ Positive ∧ AllSpectral := by
  have he : Effective := effective_iff_high.mpr
    (fun N hn hen => h N hen (beyond_log (by omega)))
  exact ⟨he,positive_of_effective he,all_of_effective he⟩
theorem positive_iff_beyond :
    Positive ↔ ∀ N : ℕ, 1210000 < N → Even N → 0 < count N := by
  rw [positive_iff_count]
  constructor
  · exact fun h N hn he => h N (by omega) he
  intro h N hN he
  rcases le_or_gt N 1210000 with h₁|h₁
  · exact verified_count (by omega) h₁ he
  · exact h N h₁ he
def unresolved (K : ℕ) := Finset.Ioc 605000 ((K-1)/2)
theorem unresolved_mem {m K : ℕ} :
    m ∈ unresolved K ↔ 1210000 < 2*m ∧ 2*m < K := by
  rw [unresolved,Finset.mem_Ioc]
  omega
theorem unresolved_card (K : ℕ) :
    (unresolved K).card = (remaining K).card - 555000 := by
  rw [remaining_card,unresolved,Nat.card_Ioc]
  omega
theorem precise_gap {K : ℕ} (h : High K) :
    AllSpectral ∧ Positive ↔ ∀ m ∈ unresolved K, 0 < count (2*m) := by
  rw [all_iff_positive,and_self,positive_iff_beyond]
  constructor
  · exact fun hp m hm => hp _ (unresolved_mem.mp hm).1 (even_two_mul m)
  intro hp N hN he
  rcases le_or_gt K N with h₁|h₁
  · exact high_count h h₁ he
  obtain ⟨m,hm⟩ := he
  rw [show N = 2*m by omega]
  exact hp m (unresolved_mem.mpr (by omega))
theorem precise_effective {K : ℕ} (h : High K) :
    Effective ↔ ∀ m ∈ unresolved K,
      ((2*m:ℕ):ℝ) / (74 * Real.log (2*m : ℕ) ^ 2) < (count (2*m):ℝ) := by
  rw [effective_iff_high]
  constructor
  · intro hp m hm
    obtain ⟨_,_⟩ := unresolved_mem.mp hm
    exact hp _ (by omega) (even_two_mul m)
  intro hp N hN he
  rcases le_or_gt K N with h₁|h₁
  · exact h N h₁ he
  obtain ⟨m,hm⟩ := he
  rw [show N = 2*m by omega]
  exact hp m (unresolved_mem.mpr (by omega))
theorem ready_short {K : ℕ} (h : High K) (hk : K ≤ 1210002) :
    Effective ∧ Positive ∧ AllSpectral := by
  have he := effective_iff_high.mpr
    (fun N hn hen => h N (hk.trans hn) hen)
  exact ⟨he,positive_of_effective he,all_of_effective he⟩
end
end ChenMiddle
end

/- FortEarlySemantics -/
section
namespace ChenEarly
open ChenMiddle
theorem candidate {n d : ℕ} (hp : d.Prime) (ho : d % 2 = 1) (h : d ≤ 2*n+1) :
    d ∈ candidates n := by
  have h2 := hp.two_le
  have hdiv (p : ℕ) (hp1 : 1 < p) (hp7 : p ≤ 7) (hd : 7 < d) : d % p ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with hh | hh <;> omega
  simp only [candidates, List.mem_filter, List.mem_map, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨d/2-1, by omega, by omega⟩, ?_⟩
  rcases le_or_gt d 7 with hd|hd
  · exact Or.inl hd
  exact Or.inr ⟨⟨hdiv 3 (by decide) (by decide) hd, hdiv 5 (by decide) (by decide) hd⟩,
    hdiv 7 (by decide) (by decide) hd⟩
theorem struck_bit {a size j d : ℕ} (hd : 0 < d) (hj : j < size)
    (ht : d ∣ ((a+(d+1)/2) % d + j)) (ds : List ℕ) (hm : d ∈ ds) :
    (struck a size ds).testBit j = true := by
  induction ds with
  | nil => simp at hm
  | cons e ds ih =>
    rw [struck, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he|hm
    · subst e
      left
      rw [Nat.testBit_shiftRight]
      change (ChenBlocks.stripe d (size/d+2)).testBit _ = true
      rw [ChenBlocks.stripe_bits hd]
      refine ⟨((a+(d+1)/2) % d + j)/d, ?_, (Nat.mul_div_cancel' ht).symm⟩
      rw [Nat.div_lt_iff_lt_mul hd, Nat.add_mul, Nat.mul_comm (size/d)]
      have := Nat.mod_lt (a+(d+1)/2) hd
      have := Nat.mod_lt size hd
      have := Nat.mod_add_div size d
      omega
    · exact Or.inr (ih hm)
theorem rough {n a size j : ℕ} (hj : j < size)
    (hb : (struck a size (candidates n)).testBit j = false) :
    ∀ d : ℕ, d.Prime → d ∣ (2*(a+j)+1) → 2*n+1 < d := by
  intro d hp hd
  by_contra! h
  have ho : d % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    intro e
    subst d
    omega)
  have ha : d ∣ 2*(a+(d+1)/2+j) := by
    rw [show 2*(a+(d+1)/2+j) = (2*(a+j)+1)+d by omega]
    exact dvd_add hd dvd_rfl
  have h2 := hp.two_le
  have hnd : ¬d ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hdiv : d ∣ ((a+(d+1)/2) % d + j) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact (hp.dvd_mul.mp ha).resolve_left hnd
  have hx := struck_bit hp.pos hj hdiv _ (candidate hp ho h)
  simp [hb] at hx
theorem prime_slot {b r : ℕ} {rs : List ℕ}
    (hb : margin < b) (hu : 2*b ≤ 659500001)
    (hp : primeCheck b rs = true) (hr : r ∈ rs) :
    r < margin ∧ (2*b-2*r-1).Prime := by
  unfold primeCheck at hp
  have h := List.all_eq_true.mp hp r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hr',ht⟩ := h
  refine ⟨hr', ?_⟩
  have hv := rough (show margin-1-r < margin by omega) ht
  rw [show 2*(b-margin+(margin-1-r))+1 = 2*b-2*r-1 by omega] at hv
  by_contra hn
  have hq := Nat.minFac_prime (by omega : 2*b-2*r-1 ≠ 1)
  have hl := hv _ hq (Nat.minFac_dvd _)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < 2*b-2*r-1) hn
  nlinarith [show 2*b-2*r-1 ≤ 659500001 by omega]
theorem pair_of_rough {q : ℕ} (hlo : 1 < q) (hhi : q < 1000000000)
    (h : ∀ d : ℕ, d.Prime → d ∣ q → 999 < d) : pair q := by
  by_cases hp : q.Prime
  · exact Or.inl hp
  right
  have hd := Nat.minFac_prime (by omega : q ≠ 1)
  have hmin := h _ hd (Nat.minFac_dvd _)
  obtain ⟨r, he⟩ := Nat.minFac_dvd q
  have hr : 1 < r := by
    by_contra! hr
    rcases show r = 0 ∨ r = 1 by omega with hr|hr
    · rw [hr, Nat.mul_zero] at he
      omega
    rw [hr, Nat.mul_one] at he
    exact hp (he.symm ▸ hd)
  refine ⟨q.minFac, r, hd, ?_, he⟩
  by_contra hn
  have hfr := Nat.minFac_prime (by omega : r ≠ 1)
  have hdiv : r ∣ q := ⟨q.minFac, by rw [Nat.mul_comm]; exact he⟩
  have hmin' := h _ hfr ((Nat.minFac_dvd r).trans hdiv)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < r) hn
  have hr' : 1000000 ≤ r := by nlinarith
  have := Nat.mul_le_mul (show 1000 ≤ q.minFac by omega) hr'
  omega
theorem missed {size bad i : ℕ} (hi : i < size) (rs : List ℕ)
    (hh : (holes size bad rs).testBit i = false) :
    ∃ r ∈ rs, bad.testBit (r+i) = false := by
  induction rs with
  | nil =>
    simp [holes, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi] at hh
  | cons r rs ih =>
    rw [holes, Nat.testBit_and, Nat.testBit_shiftRight] at hh
    cases he : bad.testBit (r+i) with
    | false => exact ⟨r, List.mem_cons_self, he⟩
    | true =>
      rw [he, Bool.true_and] at hh
      obtain ⟨r',hr',hm⟩ := ih hh
      exact ⟨r', List.mem_cons_of_mem _ hr', hm⟩
theorem central_coprime {m p : ℕ} (hp : p.Prime) (ht : 2 < p)
    (hl : p < m) (hu : m < 2*p) : p.Coprime (2*m) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hnd : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp h).resolve_left hnd
  have h2 : 2 ≤ k := by
    by_contra! hk'
    have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left p h2
  omega
def Region (l u : ℕ) : Prop := ∀ m : ℕ, l ≤ m → m < u → 0 < count (2*m)
theorem join {l v u : ℕ} (left : Region l v) (right : Region v u) : Region l u := by
  intro m hl hu
  rcases lt_or_ge m v with h|h
  · exact left m hl h
  exact right m h hu
theorem from_checks {b l u : ℕ} {rs : List ℕ}
    (hp : primeCheck b rs = true) (hc : check b rs l u = true)
    (hw : bounds b l u) : Region l u := by
  classical
  intro m hl hu
  obtain ⟨hb,hb',hub,hu'⟩ := hw
  simp only [check, beq_iff_eq] at hc
  obtain ⟨r,hr,hbit⟩ := missed (show m-l < u-l by omega) rs
    (by rw [hc]; simp)
  obtain ⟨hr',hp'⟩ := prime_slot hb (by omega) hp hr
  have hrough := rough (show r+(m-l) < u-l+margin by omega) hbit
  let p := 2*b-2*r-1
  have hpm : p < m := by unfold p; omega
  have hmp : m < 2*p := by unfold p; omega
  have hpt : 2 < p := by
    have : 1 < margin := by decide
    unfold p
    omega
  have he : 2*(l-b+(r+(m-l)))+1 = 2*m-p := by unfold p; omega
  rw [he] at hrough
  have hpair : pair (2*m-p) := pair_of_rough (by omega) (by omega) hrough
  have hg := central_coprime hp' hpt hpm hmp
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hg⟩,
      hp', hpair⟩⟩
end ChenEarly
end

/- FortEarlyCovered -/
section
namespace ChenEarly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem covered : Region 605001 659500001 :=
  (join (join (join (join (join (join (join (join (from_checks primes0 tested0 (by decide)) (from_checks primes1 tested1 (by decide))) (join (from_checks primes2 tested2 (by decide)) (from_checks primes2 tested3 (by decide)))) (join (join (from_checks primes3 tested4 (by decide)) (from_checks primes3 tested5 (by decide))) (join (from_checks primes3 tested6 (by decide)) (join (from_checks primes4 tested7 (by decide)) (from_checks primes4 tested8 (by decide)))))) (join (join (join (from_checks primes4 tested9 (by decide)) (from_checks primes4 tested10 (by decide))) (join (from_checks primes4 tested11 (by decide)) (from_checks primes5 tested12 (by decide)))) (join (join (from_checks primes5 tested13 (by decide)) (from_checks primes5 tested14 (by decide))) (join (from_checks primes5 tested15 (by decide)) (join (from_checks primes5 tested16 (by decide)) (from_checks primes5 tested17 (by decide))))))) (join (join (join (join (from_checks primes5 tested18 (by decide)) (from_checks primes5 tested19 (by decide))) (join (from_checks primes5 tested20 (by decide)) (from_checks primes6 tested21 (by decide)))) (join (join (from_checks primes6 tested22 (by decide)) (from_checks primes6 tested23 (by decide))) (join (from_checks primes6 tested24 (by decide)) (join (from_checks primes6 tested25 (by decide)) (from_checks primes6 tested26 (by decide)))))) (join (join (join (from_checks primes6 tested27 (by decide)) (from_checks primes6 tested28 (by decide))) (join (from_checks primes6 tested29 (by decide)) (from_checks primes6 tested30 (by decide)))) (join (join (from_checks primes6 tested31 (by decide)) (from_checks primes6 tested32 (by decide))) (join (from_checks primes6 tested33 (by decide)) (join (from_checks primes6 tested34 (by decide)) (from_checks primes6 tested35 (by decide)))))))) (join (join (join (join (join (from_checks primes6 tested36 (by decide)) (from_checks primes6 tested37 (by decide))) (join (from_checks primes6 tested38 (by decide)) (from_checks primes7 tested39 (by decide)))) (join (join (from_checks primes7 tested40 (by decide)) (from_checks primes7 tested41 (by decide))) (join (from_checks primes7 tested42 (by decide)) (join (from_checks primes7 tested43 (by decide)) (from_checks primes7 tested44 (by decide)))))) (join (join (join (from_checks primes7 tested45 (by decide)) (from_checks primes7 tested46 (by decide))) (join (from_checks primes7 tested47 (by decide)) (from_checks primes7 tested48 (by decide)))) (join (join (from_checks primes7 tested49 (by decide)) (from_checks primes7 tested50 (by decide))) (join (from_checks primes7 tested51 (by decide)) (join (from_checks primes7 tested52 (by decide)) (from_checks primes7 tested53 (by decide))))))) (join (join (join (join (from_checks primes7 tested54 (by decide)) (from_checks primes7 tested55 (by decide))) (join (from_checks primes7 tested56 (by decide)) (from_checks primes7 tested57 (by decide)))) (join (join (from_checks primes7 tested58 (by decide)) (from_checks primes7 tested59 (by decide))) (join (from_checks primes7 tested60 (by decide)) (join (from_checks primes7 tested61 (by decide)) (from_checks primes7 tested62 (by decide)))))) (join (join (join (from_checks primes7 tested63 (by decide)) (from_checks primes7 tested64 (by decide))) (join (from_checks primes7 tested65 (by decide)) (from_checks primes7 tested66 (by decide)))) (join (join (from_checks primes7 tested67 (by decide)) (from_checks primes7 tested68 (by decide))) (join (from_checks primes7 tested69 (by decide)) (join (from_checks primes7 tested70 (by decide)) (from_checks primes7 tested71 (by decide))))))))) (join (join (join (join (join (join (from_checks primes7 tested72 (by decide)) (from_checks primes7 tested73 (by decide))) (join (from_checks primes7 tested74 (by decide)) (from_checks primes8 tested75 (by decide)))) (join (join (from_checks primes8 tested76 (by decide)) (from_checks primes8 tested77 (by decide))) (join (from_checks primes8 tested78 (by decide)) (join (from_checks primes8 tested79 (by decide)) (from_checks primes8 tested80 (by decide)))))) (join (join (join (from_checks primes8 tested81 (by decide)) (from_checks primes8 tested82 (by decide))) (join (from_checks primes8 tested83 (by decide)) (from_checks primes8 tested84 (by decide)))) (join (join (from_checks primes8 tested85 (by decide)) (from_checks primes8 tested86 (by decide))) (join (from_checks primes8 tested87 (by decide)) (join (from_checks primes8 tested88 (by decide)) (from_checks primes8 tested89 (by decide))))))) (join (join (join (join (from_checks primes8 tested90 (by decide)) (from_checks primes8 tested91 (by decide))) (join (from_checks primes8 tested92 (by decide)) (from_checks primes8 tested93 (by decide)))) (join (join (from_checks primes8 tested94 (by decide)) (from_checks primes8 tested95 (by decide))) (join (from_checks primes8 tested96 (by decide)) (join (from_checks primes8 tested97 (by decide)) (from_checks primes8 tested98 (by decide)))))) (join (join (join (from_checks primes8 tested99 (by decide)) (from_checks primes8 tested100 (by decide))) (join (from_checks primes8 tested101 (by decide)) (from_checks primes8 tested102 (by decide)))) (join (join (from_checks primes8 tested103 (by decide)) (from_checks primes8 tested104 (by decide))) (join (from_checks primes8 tested105 (by decide)) (join (from_checks primes8 tested106 (by decide)) (from_checks primes8 tested107 (by decide)))))))) (join (join (join (join (join (from_checks primes8 tested108 (by decide)) (from_checks primes8 tested109 (by decide))) (join (from_checks primes8 tested110 (by decide)) (from_checks primes8 tested111 (by decide)))) (join (join (from_checks primes8 tested112 (by decide)) (from_checks primes8 tested113 (by decide))) (join (from_checks primes8 tested114 (by decide)) (join (from_checks primes8 tested115 (by decide)) (from_checks primes8 tested116 (by decide)))))) (join (join (join (from_checks primes8 tested117 (by decide)) (from_checks primes8 tested118 (by decide))) (join (from_checks primes8 tested119 (by decide)) (from_checks primes8 tested120 (by decide)))) (join (join (from_checks primes8 tested121 (by decide)) (from_checks primes8 tested122 (by decide))) (join (from_checks primes8 tested123 (by decide)) (join (from_checks primes8 tested124 (by decide)) (from_checks primes8 tested125 (by decide))))))) (join (join (join (join (from_checks primes8 tested126 (by decide)) (from_checks primes8 tested127 (by decide))) (join (from_checks primes8 tested128 (by decide)) (from_checks primes8 tested129 (by decide)))) (join (join (from_checks primes8 tested130 (by decide)) (from_checks primes8 tested131 (by decide))) (join (from_checks primes8 tested132 (by decide)) (join (from_checks primes8 tested133 (by decide)) (from_checks primes8 tested134 (by decide)))))) (join (join (join (from_checks primes8 tested135 (by decide)) (from_checks primes8 tested136 (by decide))) (join (from_checks primes8 tested137 (by decide)) (from_checks primes8 tested138 (by decide)))) (join (join (from_checks primes8 tested139 (by decide)) (from_checks primes8 tested140 (by decide))) (join (from_checks primes8 tested141 (by decide)) (join (from_checks primes8 tested142 (by decide)) (from_checks primes8 tested143 (by decide)))))))))) (join (join (join (join (join (join (join (from_checks primes8 tested144 (by decide)) (from_checks primes8 tested145 (by decide))) (join (from_checks primes8 tested146 (by decide)) (from_checks primes9 tested147 (by decide)))) (join (join (from_checks primes9 tested148 (by decide)) (from_checks primes9 tested149 (by decide))) (join (from_checks primes9 tested150 (by decide)) (join (from_checks primes9 tested151 (by decide)) (from_checks primes9 tested152 (by decide)))))) (join (join (join (from_checks primes9 tested153 (by decide)) (from_checks primes9 tested154 (by decide))) (join (from_checks primes9 tested155 (by decide)) (from_checks primes9 tested156 (by decide)))) (join (join (from_checks primes9 tested157 (by decide)) (from_checks primes9 tested158 (by decide))) (join (from_checks primes9 tested159 (by decide)) (join (from_checks primes9 tested160 (by decide)) (from_checks primes9 tested161 (by decide))))))) (join (join (join (join (from_checks primes9 tested162 (by decide)) (from_checks primes9 tested163 (by decide))) (join (from_checks primes9 tested164 (by decide)) (from_checks primes9 tested165 (by decide)))) (join (join (from_checks primes9 tested166 (by decide)) (from_checks primes9 tested167 (by decide))) (join (from_checks primes9 tested168 (by decide)) (join (from_checks primes9 tested169 (by decide)) (from_checks primes9 tested170 (by decide)))))) (join (join (join (from_checks primes9 tested171 (by decide)) (from_checks primes9 tested172 (by decide))) (join (from_checks primes9 tested173 (by decide)) (from_checks primes9 tested174 (by decide)))) (join (join (from_checks primes9 tested175 (by decide)) (from_checks primes9 tested176 (by decide))) (join (from_checks primes9 tested177 (by decide)) (join (from_checks primes9 tested178 (by decide)) (from_checks primes9 tested179 (by decide)))))))) (join (join (join (join (join (from_checks primes9 tested180 (by decide)) (from_checks primes9 tested181 (by decide))) (join (from_checks primes9 tested182 (by decide)) (from_checks primes9 tested183 (by decide)))) (join (join (from_checks primes9 tested184 (by decide)) (from_checks primes9 tested185 (by decide))) (join (from_checks primes9 tested186 (by decide)) (join (from_checks primes9 tested187 (by decide)) (from_checks primes9 tested188 (by decide)))))) (join (join (join (from_checks primes9 tested189 (by decide)) (from_checks primes9 tested190 (by decide))) (join (from_checks primes9 tested191 (by decide)) (from_checks primes9 tested192 (by decide)))) (join (join (from_checks primes9 tested193 (by decide)) (from_checks primes9 tested194 (by decide))) (join (from_checks primes9 tested195 (by decide)) (join (from_checks primes9 tested196 (by decide)) (from_checks primes9 tested197 (by decide))))))) (join (join (join (join (from_checks primes9 tested198 (by decide)) (from_checks primes9 tested199 (by decide))) (join (from_checks primes9 tested200 (by decide)) (from_checks primes9 tested201 (by decide)))) (join (join (from_checks primes9 tested202 (by decide)) (from_checks primes9 tested203 (by decide))) (join (from_checks primes9 tested204 (by decide)) (join (from_checks primes9 tested205 (by decide)) (from_checks primes9 tested206 (by decide)))))) (join (join (join (from_checks primes9 tested207 (by decide)) (from_checks primes9 tested208 (by decide))) (join (from_checks primes9 tested209 (by decide)) (from_checks primes9 tested210 (by decide)))) (join (join (from_checks primes9 tested211 (by decide)) (from_checks primes9 tested212 (by decide))) (join (from_checks primes9 tested213 (by decide)) (join (from_checks primes9 tested214 (by decide)) (from_checks primes9 tested215 (by decide))))))))) (join (join (join (join (join (join (from_checks primes9 tested216 (by decide)) (from_checks primes9 tested217 (by decide))) (join (from_checks primes9 tested218 (by decide)) (from_checks primes9 tested219 (by decide)))) (join (join (from_checks primes9 tested220 (by decide)) (from_checks primes9 tested221 (by decide))) (join (from_checks primes9 tested222 (by decide)) (join (from_checks primes9 tested223 (by decide)) (from_checks primes9 tested224 (by decide)))))) (join (join (join (from_checks primes9 tested225 (by decide)) (from_checks primes9 tested226 (by decide))) (join (from_checks primes9 tested227 (by decide)) (from_checks primes9 tested228 (by decide)))) (join (join (from_checks primes9 tested229 (by decide)) (from_checks primes9 tested230 (by decide))) (join (from_checks primes9 tested231 (by decide)) (join (from_checks primes9 tested232 (by decide)) (from_checks primes9 tested233 (by decide))))))) (join (join (join (join (from_checks primes9 tested234 (by decide)) (from_checks primes9 tested235 (by decide))) (join (from_checks primes9 tested236 (by decide)) (from_checks primes9 tested237 (by decide)))) (join (join (from_checks primes9 tested238 (by decide)) (from_checks primes9 tested239 (by decide))) (join (from_checks primes9 tested240 (by decide)) (join (from_checks primes9 tested241 (by decide)) (from_checks primes9 tested242 (by decide)))))) (join (join (join (from_checks primes9 tested243 (by decide)) (from_checks primes9 tested244 (by decide))) (join (from_checks primes9 tested245 (by decide)) (from_checks primes9 tested246 (by decide)))) (join (join (from_checks primes9 tested247 (by decide)) (from_checks primes9 tested248 (by decide))) (join (from_checks primes9 tested249 (by decide)) (join (from_checks primes9 tested250 (by decide)) (from_checks primes9 tested251 (by decide)))))))) (join (join (join (join (join (join (from_checks primes9 tested252 (by decide)) (from_checks primes9 tested253 (by decide))) (join (from_checks primes9 tested254 (by decide)) (from_checks primes9 tested255 (by decide)))) (join (join (from_checks primes9 tested256 (by decide)) (from_checks primes9 tested257 (by decide))) (join (from_checks primes9 tested258 (by decide)) (join (from_checks primes9 tested259 (by decide)) (from_checks primes9 tested260 (by decide)))))) (join (join (join (from_checks primes9 tested261 (by decide)) (from_checks primes9 tested262 (by decide))) (join (from_checks primes9 tested263 (by decide)) (from_checks primes9 tested264 (by decide)))) (join (join (from_checks primes9 tested265 (by decide)) (from_checks primes9 tested266 (by decide))) (join (from_checks primes9 tested267 (by decide)) (join (from_checks primes9 tested268 (by decide)) (from_checks primes9 tested269 (by decide))))))) (join (join (join (join (from_checks primes9 tested270 (by decide)) (from_checks primes9 tested271 (by decide))) (join (from_checks primes9 tested272 (by decide)) (from_checks primes9 tested273 (by decide)))) (join (join (from_checks primes9 tested274 (by decide)) (from_checks primes9 tested275 (by decide))) (join (from_checks primes9 tested276 (by decide)) (join (from_checks primes9 tested277 (by decide)) (from_checks primes9 tested278 (by decide)))))) (join (join (join (from_checks primes9 tested279 (by decide)) (from_checks primes9 tested280 (by decide))) (join (from_checks primes9 tested281 (by decide)) (from_checks primes9 tested282 (by decide)))) (join (join (from_checks primes9 tested283 (by decide)) (from_checks primes9 tested284 (by decide))) (join (from_checks primes9 tested285 (by decide)) (join (from_checks primes9 tested286 (by decide)) (from_checks primes9 tested287 (by decide)))))))) (join (join (join (join (from_checks primes9 tested288 (by decide)) (join (from_checks primes9 tested289 (by decide)) (from_checks primes9 tested290 (by decide)))) (join (join (from_checks primes10 tested291 (by decide)) (from_checks primes10 tested292 (by decide))) (join (from_checks primes10 tested293 (by decide)) (from_checks primes10 tested294 (by decide))))) (join (join (join (from_checks primes10 tested295 (by decide)) (from_checks primes10 tested296 (by decide))) (join (from_checks primes10 tested297 (by decide)) (from_checks primes10 tested298 (by decide)))) (join (join (from_checks primes10 tested299 (by decide)) (from_checks primes10 tested300 (by decide))) (join (from_checks primes10 tested301 (by decide)) (from_checks primes10 tested302 (by decide)))))) (join (join (join (join (from_checks primes10 tested303 (by decide)) (from_checks primes10 tested304 (by decide))) (join (from_checks primes10 tested305 (by decide)) (from_checks primes10 tested306 (by decide)))) (join (join (from_checks primes10 tested307 (by decide)) (from_checks primes10 tested308 (by decide))) (join (from_checks primes10 tested309 (by decide)) (from_checks primes10 tested310 (by decide))))) (join (join (join (from_checks primes10 tested311 (by decide)) (from_checks primes10 tested312 (by decide))) (join (from_checks primes10 tested313 (by decide)) (from_checks primes10 tested314 (by decide)))) (join (join (from_checks primes10 tested315 (by decide)) (from_checks primes10 tested316 (by decide))) (join (from_checks primes10 tested317 (by decide)) (from_checks primes10 tested318 (by decide)))))))))))
end ChenEarly
end

/- FortEarlyMain -/
section
namespace ChenEarly
open ChenMiddle
theorem finite_count {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 1319000000) (he : Even N) :
    0 < count N := by
  rcases le_or_gt N 1210000 with h|h
  · exact verified_count hl h he
  obtain ⟨m,hm⟩ := he
  rw [show N = 2*m by omega]
  exact covered m (by omega) (by omega)
theorem finite_spectral {N : ℕ} [NeZero N] (hl : 8 ≤ N)
    (hu : N ≤ 1319000000) (he : Even N) : 0 < spectral N :=
  (spectral_pos_iff N).mpr (finite_count hl hu he)
theorem exp21_bounds : (1318815732 : ℝ) < Real.exp 21 ∧ Real.exp 21 < 1318815736 := by
  rw [show (21:ℝ) = (21:ℕ)*1 by norm_num, Real.exp_nat_mul]
  constructor
  · exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 21)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 21)
      (by norm_num)
theorem even_of_log {N : ℕ} (hl : 0 < N) (hu : Real.log N ≤ 21) (he : Even N) :
    N ≤ 1318815734 := by
  have hh := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < N)).mp hu
  have h : N < 1318815736 := by exact_mod_cast hh.trans_lt exp21_bounds.2
  have := Nat.even_iff.mp he
  omega
theorem count_of_log {N : ℕ} (hl : 8 ≤ N) (hu : Real.log N ≤ 21) (he : Even N) :
    0 < count N :=
  finite_count hl ((even_of_log (by omega) hu he).trans (by decide)) he
theorem spectral_of_log {N : ℕ} [NeZero N] (hl : 8 ≤ N)
    (hu : Real.log N ≤ 21) (he : Even N) : 0 < spectral N :=
  (spectral_pos_iff N).mpr (count_of_log hl hu he)
theorem positive_iff_above :
    Positive ↔ ∀ N : ℕ, Even N → 21 < Real.log N → 0 < count N := by
  rw [positive_iff_count]
  constructor
  · intro h N he hu
    have hp : 0 < N := by
      by_contra! hn
      norm_num [Nat.eq_zero_of_le_zero hn] at hu
    have hN := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < N)).mp hu
    have : 1318815732 < N := by exact_mod_cast exp21_bounds.1.trans hN
    exact h N (by omega) he
  intro h N hN he
  rcases le_or_gt (Real.log N) 21 with h'|h'
  · exact count_of_log (by omega) h' he
  exact h N he h'
theorem all_iff_above :
    AllSpectral ↔ ∀ N : ℕ, Even N → 21 < Real.log N → 0 < count N :=
  all_iff_positive.trans positive_iff_above
theorem positive_iff_tail :
    Positive ↔ ∀ N : ℕ, 1319000000 < N → Even N → 0 < count N := by
  rw [positive_iff_count]
  constructor
  · exact fun h N hn he => h N (by omega) he
  intro h N hn he
  rcases le_or_gt N 1319000000 with hu|hu
  · exact finite_count (by omega) hu he
  exact h N hu he
theorem all_iff_tail :
    AllSpectral ↔ ∀ N : ℕ, 1319000000 < N → Even N → 0 < count N :=
  all_iff_positive.trans positive_iff_tail
end ChenEarly
end
