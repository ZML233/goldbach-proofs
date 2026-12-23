import Conjectures.Goldbach.DswFive.Marks.Limit
-- SPDX-License-Identifier: Apache-2.0

/-! ## Territory -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open HatDensity
def bot (i : ℕ) := (i:ℝ)/7200
def top (i : ℕ) := ((i:ℝ)+1)/7200
def low (i : ℕ) := cut (7198-2*i)
def gap : ℝ := 1/100000000
def off : ℝ := 1/10000000

/-- Ranges of the cells where we discard the composite right marks. -/
structure Territory (i j : ℕ) : Prop where
  i1 : 2816 ≤ i
  i2 : i ≤ 3272
  j1 : 2503 ≤ j
  j2 : j ≤ 2954
  sep : j+184 ≤ i
  edge : 5*i+2*j ≤ 21600
  wedge : 7*j+9 ≤ 14400+2*i

variable {i j : ℕ}

lemma low_eq {t : ℕ} (ht : t ≤ 3272) : low t = 1-2*top t-slack := by
  unfold low cut top
  rw [Nat.cast_sub (by omega : 2*t ≤ 7198),Nat.cast_mul]
  push_cast
  ring

structure Bounds (i j : ℕ) : Prop where
  xmin : 1/6 ≤ low j
  xmax : top i ≤ 3*low j
  xrest : 1-bot i < 4*low j
  xpos : 0 < bot i
  xend : top i < 1
  yfirst : gap < low i
  yone : low i ≤ cut j
  ypos : 0 < bot j
  yend : top j ≤ 1
  ynext : top j ≤ 2*cut j
  pgap : top j/2+gap ≤ bot i/2
  pmax : top i-low j ≤ bot j
  pwin : top i-low j+2*top j+gap ≤ 1+low i
  smax : (1-bot i)/2 ≤ bot j
  swin : (1-bot i)/2+2*top j+gap ≤ 1+low i
  later : top j ≤ 3*(low j-off)
  lgap : top j-low j+off+gap ≤ (1-top i)/2
  lmax : 1-bot i-low j ≤ bot j
  lwin : 1-bot i-low j+2*top j+gap ≤ 1+bot j/2

lemma Territory.bounds (h : Territory i j) : Bounds i j := by
  have hi := low_eq h.i2
  have hj := low_eq (h.j2.trans (by decide : 2954 ≤ 3272))
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have aa : (2816:ℝ) ≤ i := by exact_mod_cast a
  have bb : (i:ℝ) ≤ 3272 := by exact_mod_cast b
  have cc : (2503:ℝ) ≤ j := by exact_mod_cast c
  have dd : (j:ℝ) ≤ 2954 := by exact_mod_cast d
  have ee : (j:ℝ)+184 ≤ i := by exact_mod_cast e
  have ff : 5*(i:ℝ)+2*j ≤ 21600 := by exact_mod_cast f
  have gg : 7*(j:ℝ)+9 ≤ 14400+2*i := by exact_mod_cast g
  constructor <;> simp only [hi,hj,bot,top,cut,slack,gap,off] <;>
    linarith only [aa,bb,cc,dd,ee,ff,gg]

end DswMarks
end
end

/-! ## Labels -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Model in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open EightSecondProof
lemma mLabels_map_fst (m : Multiset ℕ) :
    ((Finset.univ : Finset ↥(mLabels m)).val.map fun x => x.1.1) = m := by
  ext d
  have hmap : ((Finset.univ : Finset ↥(mLabels m)).val.map fun x => x.1.1) =
      (mLabels m).val.map Prod.fst := by
    change ((mLabels m).attach.val.map (Prod.fst ∘ Subtype.val)) = _
    rw [Finset.attach_val, ← Multiset.map_map, Multiset.attach_map_val]
  rw [hmap]
  have hcnt : Multiset.count d ((mLabels m).val.map Prod.fst) =
      ((mLabels m).filter (fun p => p.1 = d)).card := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Multiset.filter (fun p : ℕ × ℕ => d = p.1) (mLabels m).val).card =
      (Multiset.filter (fun p : ℕ × ℕ => p.1 = d) (mLabels m).val).card
    congr 1
    exact Multiset.filter_congr fun p _ => eq_comm
  rw [hcnt]
  by_cases hd : d ∈ m
  · have hfilt : (mLabels m).filter (fun p => p.1 = d) =
        (Finset.range (m.count d)).image (fun i => (d, i)) := by
      ext ⟨a, b⟩
      simp only [mLabels, mem_filter, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range]
      constructor
      · rintro ⟨⟨d', _, i, hi, heq⟩, ha⟩
        have hda : d' = d := by cases heq; exact ha
        subst hda
        exact ⟨i, hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        exact ⟨⟨d, hd, i, hi, heq⟩, by cases heq; rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_range]
  · have hfilt : (mLabels m).filter (fun p => p.1 = d) = ∅ := by
      ext ⟨a, b⟩
      simp only [mLabels, mem_filter, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range,
        notMem_empty, iff_false]
      rintro ⟨⟨d', hd', i, _, heq⟩, ha⟩
      have : d' = d := by cases heq; exact ha
      exact hd (this ▸ hd')
    rw [hfilt, Finset.card_empty, Multiset.count_eq_zero.mpr hd]

lemma sum_mLabels_wt {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n) :
    (∑ x : ↥(mLabels m), (x.1.1 : ℝ) / n) = 1 := by
  have h1 : ∑ x : ↥(mLabels m), x.1.1 = n :=
    (congrArg Multiset.sum (mLabels_map_fst m)).trans hm
  rw [← Finset.sum_div, ← Nat.cast_sum, h1, div_self (by positivity)]



variable {i j n : ℕ} {m : Multiset ℕ}

lemma chosen_mem (x : ↥(mLabels m)) : x.1.1 ∈ m :=
  Multiset.count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) ((mem_mLabels m _).mp x.2))

lemma wt_lb {ι : Type} {S : Finset ι} {t : ι → ℝ} {c : ℝ}
    (h : ∀ x ∈ S, c ≤ t x) : S.card*c ≤ ∑ x ∈ S, t x := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma short_labels (h : Bounds i j) (hn : 1 ≤ n) (hm : m.sum=n)
    (ha : ∀ x ∈ m, low j ≤ (x:ℝ)/n) : m.card ≤ 6 := by
  have ht := wt_lb (S:=univ) (t:=fun x : ↥(mLabels m) => (x.1.1:ℝ)/n)
    (c:=1/6) (fun x _ => h.xmin.trans (ha _ (chosen_mem x)))
  rw [sum_mLabels_wt hn hm,card_univ,Fintype.card_coe,card_mLabels] at ht
  exact_mod_cast (show (m.card:ℝ) ≤ 6 by linarith only [ht])

lemma half_label {S : Finset ↥(mLabels m)} (h : S.card=2) (n : ℕ) :
    ∃ x ∈ m, ∃ y ∈ m, (x:ℝ)/n ≤ (y:ℝ)/n ∧ x/(n:ℝ)+y/(n:ℝ)=mass n m S := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
  rw [mass,sum_pair hxy]
  rcases le_total ((x.1.1:ℝ)/n) ((y.1.1:ℝ)/n) with e|e
  · exact ⟨_,chosen_mem x,_,chosen_mem y,e,rfl⟩
  · exact ⟨_,chosen_mem y,_,chosen_mem x,e,add_comm ..⟩

lemma card_split (h : Bounds i j) (hn : 1 ≤ n) (hm : m.sum=n)
    (ha : ∀ x ∈ m, low j ≤ (x:ℝ)/n) (ho : Odd m.card)
    {S : Finset ↥(mLabels m)} (hv : mass n m S ∈ box i) :
    S.card=2 ∨ Sᶜ.card=2 ∧ mass n m Sᶜ = 1-mass n m S := by
  have hh : mass n m S + mass n m Sᶜ = 1 :=
    (sum_add_sum_compl S _).trans (sum_mLabels_wt hn hm)
  have hs (U : Finset ↥(mLabels m)) : (U.card:ℝ)*low j ≤ mass n m U :=
    wt_lb fun x _ => ha _ (chosen_mem x)
  have hb : 0 < low j := by linarith only [h.xmin]
  have hl : bot i ≤ mass n m S := hv.1
  have hu : mass n m S < top i := hv.2
  have hpos : 0 < S.card := by
    by_contra! hh'
    have he : S = ∅ := card_eq_zero.mp (by omega)
    simp only [he,mass,sum_empty] at hl
    exact h.xpos.not_ge hl
  have hr : 0 < Sᶜ.card := by
    by_contra! hh'
    have he : Sᶜ = ∅ := card_eq_zero.mp (by omega)
    have hz : mass n m Sᶜ = 0 := by rw [he,mass,sum_empty]
    linarith only [hh,hz,hu,h.xend]
  have hle : (S.card:ℝ) < 3 := (mul_lt_mul_iff_left₀ hb).mp
    ((hs S).trans_lt (hu.trans_le h.xmax))
  have hle' : (Sᶜ.card:ℝ) < 4 := (mul_lt_mul_iff_left₀ hb).mp
    ((hs Sᶜ).trans_lt (by linarith only [hh,hl,h.xrest]))
  have ht := card_add_card_compl S
  rw [Fintype.card_coe,card_mLabels] at ht
  norm_cast at hle hle'
  obtain ⟨k,hk⟩ := ho
  by_cases he : S.card=2
  · exact .inl he
  · exact .inr ⟨by omega,by linarith only [hh]⟩

end DswMarks
end
end

/-! ## Strategy -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open EightSecondProof
variable {i j n a : ℕ} {m : Multiset ℕ}

def Double (i j n : ℕ) (m : Multiset ℕ) :=
  ∃ y ∈ m, bot i/2 ≤ (y:ℝ)/n ∧ (y:ℝ)/n ≤ top i-low j

def Single (i j n : ℕ) (m : Multiset ℕ) :=
  (∃ x ∈ m, low j ≤ (x:ℝ)/n ∧ (x:ℝ)/n ≤ (1-bot i)/2) ∧
  (∃ y ∈ m, (1-top i)/2 ≤ (y:ℝ)/n ∧ (y:ℝ)/n ≤ 1-bot i-low j)

def Strategy (i j n : ℕ) (m : Multiset ℕ) (q : Bool) :=
  if q then Double i j n m else Single i j n m

theorem strategy (h : Bounds i j) (hn : 1 ≤ n) (hm : m.sum=n)
    (ha : ∀ x ∈ m, low j ≤ (x:ℝ)/n) (ho : Odd m.card) (hp : plain i a 0 n m ≠ 0) :
    Double i j n m ∨ Single i j n m := by
  have hex : ∃ S : Finset ↥(mLabels m), mass n m S ∈ box i := by
    by_contra! he
    exact hp (sum_eq_zero fun S _ => ite_eq_right fun hh => he _ hh.2)
  obtain ⟨S,hS⟩ := hex
  have hl : bot i ≤ mass n m S := hS.1
  have hu : mass n m S < top i := hS.2
  rcases card_split h hn hm ha ho hS with h₁|⟨h₂,hc⟩
  · obtain ⟨x,hx,y,hy,e,r⟩ := half_label h₁ n
    exact .inl ⟨_,hy,by linarith only [e,r,hl],by linarith only [ha _ hx,r,hu]⟩
  · obtain ⟨x,hx,y,hy,e,r⟩ := half_label h₂ n
    right
    exact ⟨⟨_,hx,ha _ hx,by linarith only [r,hc,hl,e]⟩,
      ⟨_,hy,by linarith only [r,hc,hu,e],by linarith only [r,hc,hl,ha _ hx]⟩⟩

def base (i j a n : ℕ) (m : Multiset ℕ) :=
  if m.sum=n ∧ (∀ x ∈ m, low j ≤ (x:ℝ)/n) ∧ Odd m.card then plain i a 0 n m else 0

def part (i j a : ℕ) (q : Bool) (n : ℕ) (m : Multiset ℕ) :=
  if q = decide (Double i j n m) then base i j a n m else 0

theorem base_decomp (i j a n : ℕ) (m : Multiset ℕ) :
    base i j a n m = part i j a true n m + part i j a false n m := by
  unfold part
  cases decide (Double i j n m) <;> simp

theorem part_spec {q : Bool} (h : Bounds i j) (hn : 1 ≤ n) (hp : part i j a q n m ≠ 0) :
    Strategy i j n m q := by
  unfold part at hp
  split at hp
  next hq =>
    unfold base at hp
    split at hp
    next hh =>
      rcases strategy h hn hh.1 hh.2.1 hh.2.2 hp with hd|hs
      · rw [hq,decide_eq_true hd]
        exact hd
      · by_cases hd : Double i j n m
        · rw [hq,decide_eq_true hd]
          exact hd
        · rw [hq,decide_eq_false hd]
          exact hs
    next => contradiction
  next => contradiction

theorem part_bd (h : Bounds i j) (a : ℕ) (q : Bool) (n : ℕ) (hn : 1 ≤ n) (m : Multiset ℕ) :
    |part i j a q n m| ≤ 64 := by
  unfold part base
  split
  · split
    next hh =>
      refine (plain_bound _ _ _ _ _).trans ?_
      have h6 := short_labels h hn hh.1 hh.2.1
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h6).trans (by norm_num)
    next => norm_num
  · norm_num

end DswMarks
end
end

/-! ## Composite -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open HatDensity
variable {i j b n : ℕ} {ι : Type} [DecidableEq ι] {S : Finset ι} {f : ι → ℕ}

def composite (i j b : ℕ) : Hat.Mark := fun n {_} [_] f S =>
  simple j b (low i) n f S - simple j b (cut j) n f S

lemma composite_eq (i j b n : ℕ) (m : Multiset ℕ) :
    Z (composite i j b) n m =
    plain j b (low i) n m - plain j b (cut j) n m := by
  rw [simple_eq,simple_eq]
  simp only [Z,composite,sub_mul,sum_sub_distrib]

lemma composite_spec (h : Bounds i j) (hs : composite i j b n f S ≠ 0) :
    (∀ x ∈ S, low i ≤ (f x:ℝ)/n) ∧
    (∑ x ∈ S, (f x:ℝ)/n) ∈ box j ∧
    ∃ x ∈ S, (f x:ℝ)/n < cut j := by
  unfold composite simple at hs
  by_cases hc : ∀ x ∈ S, cut j ≤ (f x:ℝ)/n
  · have hl : ∀ x ∈ S, low i ≤ (f x:ℝ)/n := fun x hx => h.yone.trans (hc x hx)
    exact (hs (sub_eq_zero.mpr (if_congr ⟨fun x => ⟨hc,x.2⟩,fun x => ⟨hl,x.2⟩⟩ rfl rfl))).elim
  · have hh : ¬ ((∀ x ∈ S, cut j ≤ (f x:ℝ)/n) ∧ (∑ x ∈ S, (f x:ℝ)/n) ∈ box j) := fun h' => hc h'.1
    rw [ite_eq_right hh,sub_zero] at hs
    split at hs
    next ht =>
      push Not at hc
      exact ⟨ht.1,ht.2,hc⟩
    next => contradiction

theorem composite_valid (h : Bounds i j) (b : ℕ) : Valid 0 1 (composite i j b) := by
  constructor
  · intro n ι η _ _ f deg S hf
    exact congrArg₂ (·-·) ((simple_valid j b (low i)).1 n f deg S hf)
      ((simple_valid j b (cut j)).1 n f deg S hf)
  · intro n ι _ f S hs
    have ht := (composite_spec h hs).2.1
    exact ⟨h.ypos.le.trans ht.1,ht.2.le.trans h.yend⟩

theorem composite_bd (h : Bounds i j) (b n : ℕ) (f : ι → ℕ) (S : Finset ι) :
    |composite i j b n f S| ≤ 1 := by
  by_cases hs : composite i j b n f S = 0
  · simp [hs]
  obtain ⟨hl,hb,x,hx,he⟩ := composite_spec h hs
  unfold composite simple
  rw [ite_eq_left ⟨hl,hb⟩,ite_eq_right (by exact fun h' => he.not_ge (h'.1 _ hx)),sub_zero]
  exact hat_bound _ _ hb

lemma composite_two (h : Bounds i j) (hs : composite i j b n f S ≠ 0) :
    2 ≤ S.card := by
  obtain ⟨_,hb,x,hx,he⟩ := composite_spec h hs
  have hp := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  by_contra! hh
  obtain ⟨y,hy⟩ := card_eq_one.mp (show S.card=1 by omega)
  rw [hy,mem_singleton] at hx
  rw [hy,sum_singleton,← hx] at hb
  have hu : bot j ≤ (f x:ℝ)/n := hb.1
  unfold bot at hu
  unfold cut slack at he
  linarith only [he,hu]

end DswMarks
end
end

/-! ## Select -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


variable {i j b n : ℕ} {ι : Type} [DecidableEq ι] {S : Finset ι} {f : ι → ℕ}

def Goal (i j : ℕ) (q : Bool) (z : ℝ) : Prop :=
  low i ≤ z ∧ (if q then z ≤ top j/2 else
    z < low j-off ∨ (bot j/2 ≤ z ∧ z ≤ top j-low j+off))

lemma select (h : Bounds i j) (hs : composite i j b n f S ≠ 0) (q : Bool) :
    ∃ x ∈ S, Goal i j q ((f x:ℝ)/n) := by
  let g := fun x => (f x:ℝ)/n
  obtain ⟨ha,hb,z,hz,_⟩ := composite_spec h hs
  have hl : bot j ≤ ∑ x ∈ S, g x := hb.1
  have hu : ∑ x ∈ S, g x < top j := hb.2
  obtain ⟨x,hx,hmin⟩ := exists_min_image S g ⟨z,hz⟩
  have h2 := composite_two h hs
  have hp : 0 < g x := (show 0 < gap by unfold gap; norm_num).trans
    (h.yfirst.trans_le (ha _ hx))
  have hb' := wt_lb hmin
  cases q
  case true =>
    have he : (2:ℝ)*g x ≤ S.card*g x := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hp.le
    exact ⟨_,hx,ha _ hx,(show g x ≤ top j/2 by linarith only [he,hb',hu])⟩
  case false =>
    by_cases hv : g x < low j-off
    · exact ⟨_,hx,ha _ hx,Or.inl hv⟩
    have h3 : (S.card:ℝ) < 3 := (mul_lt_mul_iff_left₀ hp).mp
      (hb'.trans_lt (hu.trans_le (by linarith only [h.later,hv])))
    norm_cast at h3
    have her : (S.erase x).card = 1 := by rw [card_erase_of_mem hx]; omega
    obtain ⟨z,hzz⟩ := card_eq_one.mp her
    have hxz : S = {x,z} := by rw [← hzz,insert_erase hx]
    have hz : x ≠ z := fun e => notMem_erase x S (by rw [hzz,mem_singleton]; exact e)
    have hy : z ∈ S := by rw [hxz]; simp
    rw [hxz,sum_pair hz] at hl hu
    have hy' : bot j/2 ≤ g z ∧ g z ≤ top j-low j+off :=
      ⟨by linarith only [hl,hmin z hy],by linarith only [hu,hv]⟩
    exact ⟨_,hy,ha _ hy,Or.inr hy'⟩

end DswMarks
end
end

/-! ## Fit -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


variable {i j b n : ℕ} {m : Multiset ℕ} {q : Bool} {t : ℝ}

structure Fit (j : ℕ) (t e : ℝ) : Prop where
  space : t+gap ≤ e
  small : e ≤ bot j
  win : e+2*top j+gap ≤ 1+t

lemma fits (h : Bounds i j) (hs : Strategy i j n m q) (ht : Goal i j q t) :
    ∃ v ∈ m, Fit j t ((v:ℝ)/n) := by
  obtain ⟨ht,hq⟩ := ht
  cases q
  case true =>
    change Double _ _ _ _ at hs
    change t ≤ top j/2 at hq
    obtain ⟨v,hv,hl,hu⟩ := hs
    exact ⟨_,hv,by linarith only [hq,h.pgap,hl],hu.trans h.pmax,
      by linarith only [hu,h.pwin,ht]⟩
  case false =>
    change Single _ _ _ _ at hs
    change t < low j-off ∨ (bot j/2 ≤ t ∧ t ≤ top j-low j+off) at hq
    rcases hq with ha|⟨hl',hu'⟩
    · obtain ⟨v,hv,hl,hu⟩ := hs.1
      have hg : gap ≤ off := by unfold off gap; norm_num
      exact ⟨_,hv,by linarith only [ha,hl,hg],hu.trans h.smax,
        by linarith only [hu,h.swin,ht]⟩
    · obtain ⟨v,hv,hl,hu⟩ := hs.2
      exact ⟨_,hv,by linarith only [hu',hl,h.lgap],hu.trans h.lmax,
        by linarith only [hu,h.lwin,hl']⟩

open DswLeastPrime.Mark

def picker (j n : ℕ) : Picker := fun m t =>
  if h : ∃ v ∈ m, Fit j ((t:ℝ)/n) ((v:ℝ)/n) then h.choose else 0

theorem picker_spec (h : Bounds i j) (hs : Strategy i j n m q) {t : ℕ}
    (ht : Goal i j q ((t:ℝ)/n)) :
    picker j n m t ∈ m ∧ Fit j ((t:ℝ)/n) ((picker j n m t:ℝ)/n) := by
  have he := fits h hs ht
  rw [picker,dite_eq_left he]
  exact he.choose_spec

lemma frac_floor (hn : 1 ≤ n) : ((n/100000000:ℕ):ℝ)/n ≤ gap := by
  rw [gap,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast Nat.div_mul_le_self n 100000000

lemma fit_span {v t d : ℕ} (h : Bounds i j) (hn : 1 ≤ n)
    (ht : Goal i j q ((t:ℝ)/n)) (hv : Fit j ((t:ℝ)/n) ((v:ℝ)/n))
    (hd : (d:ℝ)/n ∈ box j) : Span n 100000000 v t (d-t) := by
  have hl : bot j ≤ (d:ℝ)/n := hd.1
  have hu : (d:ℝ)/n < top j := hd.2
  have hg := frac_floor hn
  have hn' : 0 < (n:ℝ) := by positivity
  have A : n/100000000 < t := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp (hg.trans_lt (h.yfirst.trans_le ht.1))
  have B : t+n/100000000 ≤ v := by
    have hb := (add_le_add_right hg ((t:ℝ)/n)).trans hv.space
    rw [← add_div] at hb
    exact_mod_cast (div_le_div_iff_of_pos_right hn').mp hb
  have C : v ≤ d := by
    exact_mod_cast (div_le_div_iff_of_pos_right hn').mp (hv.small.trans hl)
  have D : t < v := by
    have hlt : (t:ℝ)/n < v/(n:ℝ) := by
      have hp : 0 < gap := by unfold gap; norm_num
      linarith only [hp,hv.space]
    exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp hlt
  have E : v+2*d+n/100000000 ≤ n+t := by
    have he : (v:ℝ)/n + 2*(d/n) + ((n/100000000:ℕ):ℝ)/n ≤ (n:ℝ)/n+t/n := by
      rw [div_self hn'.ne']
      linarith only [hv.win,hu,hg]
    rw [← mul_div_assoc,← add_div,← add_div,← add_div] at he
    exact_mod_cast (div_le_div_iff_of_pos_right hn').mp he
  exact ⟨by omega,A,B,by omega,by omega⟩

end DswMarks
end
end

/-! ## Admissible -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open OddGoldbach DswLeastPrime DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors squarefree_iff_nodup_normalizedFactors)
variable {i j n : ℕ}

section
variable {p : ℕ} [OddCarrier.Data p]

lemma pr_mass {D : Poly} (hm : D.Monic) (hs : Squarefree D) (n : ℕ) :
    (∑ x ∈ FqtShort.pr D, (x.natDegree:ℝ)/n) = (D.natDegree:ℝ)/n := by
  have ha : (FqtShort.pr D).val = normalizedFactors D :=
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs)
  have he : ∑ x ∈ FqtShort.pr D, x.natDegree = D.natDegree := by
    change ((FqtShort.pr D).val.map Polynomial.natDegree).sum = _
    rw [ha]
    exact degType_sum hm
  rw [← sum_div,← Nat.cast_sum,he]

theorem admissible (h : Bounds i j) (a b : ℕ) (q : Bool) (hn : 1 ≤ n) :
    ∃ π L, Eligible (baseChar:=p) n 100000000 π L
      (part i j a q n) (applyMark (composite i j b) n) := by
  have hsel (D : Poly) : ∃ P : Poly, applyMark (composite i j b) n D ≠ 0 →
      P ∈ factors D ∧ Goal i j q ((P.natDegree:ℝ)/n) := by
    by_cases hs : applyMark (composite i j b) n D ≠ 0
    · obtain ⟨x,hx,hg⟩ := select h hs q
      exact ⟨x,fun _ => ⟨hx,hg⟩⟩
    · exact ⟨0,fun hh => (hs hh).elim⟩
  choose L hL using hsel
  refine ⟨picker j n,L,?_⟩
  intro m _ hf D hm hs hw
  obtain ⟨hx,ht⟩ := hL D hw
  obtain ⟨hv,hr⟩ := picker_spec h (part_spec h hn hf) ht
  have he := (composite_spec h hw).2.1
  rw [pr_mass hm hs n] at he
  exact ⟨hv,hx,fit_span h hn ht hr he⟩
end

variable {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]

theorem part_vanish (hp : 3 ≤ p) (h2ne : (2:F) ≠ 0) (h : Bounds i j)
    (a b : ℕ) (q : Bool) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (part i j a q n) (Z (composite i j b) n)) := by
  refine vanish hp h2ne (G:=100000000) (by decide) _ _ (composite_valid h b)
    (by norm_num : (0:ℝ)<64) (part_bd h a q)
    (fun n _ D => composite_bd h b n _ _) ?_
  let _ := mkOddData3 F p hp
  exact fun n hn => admissible h a b q hn

end DswMarks
end
end

/-! ## Delta -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


variable {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]

omit [CharP F p] in
lemma emp_add (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h (fun x => f x + g x) t =
      emp κ n s h f t + emp κ n s h g t := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, add_zero, add_mul]

lemma emp_sub {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h (fun x => f x - g x) t =
      emp κ n s h f t - emp κ n s h g t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, sub_mul]

lemma emp_sub_right {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h f (fun x => g x - t x) =
      emp κ n s h f g - emp κ n s h f t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, mul_sub]


def delta (i j b n : ℕ) (m : Multiset ℕ) :=
  plain j b (low i) n m - plain j b (HatDensity.cut j) n m

theorem delta_vanish (hp : 3 ≤ p) (h2ne : (2:F) ≠ 0) {i j : ℕ} (h : Bounds i j)
    (a b : ℕ) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (base i j a n) (delta i j b n)) := by
  have he (n : ℕ) : base i j a n = fun m =>
      part i j a true n m + part i j a false n m := funext (base_decomp i j a n)
  have hd (n : ℕ) : delta i j b n = Z (composite i j b) n :=
    (funext (composite_eq i j b n)).symm
  simp_rw [he,hd,emp_add]
  exact van_add (part_vanish hp h2ne h a b true) (part_vanish hp h2ne h a b false)

end DswMarks
end
end
