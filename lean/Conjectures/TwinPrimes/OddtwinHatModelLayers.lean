import Mathlib
import Conjectures.TwinPrimes.OddtwinLowSquareModel

/- Marking a submultiset of cycles factors the unrestricted partition law.
   The one-cycle operator and the discrete variance are from OddtwinLowSquareModel. -/
open Finset TPLowSq
namespace HatLayers
noncomputable section

abbrev M := Multiset ℕ
def P (n : ℕ) (f : M → ℝ) := ∑ p : Nat.Partition n, weight p.parts * f p.parts

lemma Pzero (f : M → ℝ) : P 0 f = f 0 := by
  let q : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hu : (univ : Finset (Nat.Partition 0)) = {q} := by
    ext p
    simp only [mem_univ, mem_singleton, true_iff]
    apply Nat.Partition.ext
    change p.parts = 0
    by_contra hn
    obtain ⟨i,hi,_⟩ := p.parts.exists_min_image id hn
    exact (p.parts_pos hi).ne (Multiset.sum_eq_zero_iff.mp p.parts_sum i hi).symm
  unfold P
  rw [hu,sum_singleton]
  simp [q,weight]

lemma prec (n : ℕ) (f : M → ℝ) :
    (n:ℝ)*P n f = ∑ j ∈ Icc 1 n, P (n-j) (fun s => f (j ::ₘ s)) := by
  unfold P
  rw [← remove_one n (fun j m => f (j ::ₘ m)), mul_sum]
  apply sum_congr rfl
  intro p _
  have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
    have he := sum_multiset_map_count p.parts id
    simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
    exact_mod_cast he.symm
  conv => lhs; rw [← hw, sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
  ring

def mark (s : M) (f : M → M → ℝ) :=
  (s.powerset.map fun t => f t (s-t)).sum

lemma splitMark (s : M) (j : ℕ) (f : M → M → ℝ) :
    mark (j ::ₘ s) f = mark s (fun a b => f (j ::ₘ a) b) +
                      mark s (fun a b => f a (j ::ₘ b)) := by
  unfold mark
  rw [Multiset.powerset_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map,add_comm]
  congr 2
  · apply Multiset.map_congr rfl
    intro t _
    simp
  · apply Multiset.map_congr rfl
    intro t ht
    rw [Multiset.cons_sub_of_le _ (Multiset.mem_powerset.mp ht)]

lemma as_fin {α : Type} [DecidableEq α] (d : α → ℕ) (V : Finset α) (f : M → M → ℝ) :
    (∑ S ∈ V.powerset, f (S.val.map d) ((V \ S).val.map d)) = mark (V.val.map d) f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [mark]
  | @insert x V hx ih =>
    rw [sum_powerset_insert hx, show (insert x V).val = x ::ₘ V.val from
      Multiset.ndinsert_of_notMem (show x ∉ V.val from hx), Multiset.map_cons, splitMark, ← ih, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun S hs => ?_
      have h : x ∉ S := fun he => hx (mem_powerset.mp hs he)
      rw [show insert x V \ insert x S = V \ S by ext a; by_cases e : a=x <;> simp [e,hx],
        show (insert x S).val = x ::ₘ S.val from Multiset.ndinsert_of_notMem (show x ∉ S.val from h),
        Multiset.map_cons]
    · refine sum_congr rfl fun S hs => ?_
      have h : x ∉ S := fun he => hx (mem_powerset.mp hs he)
      rw [show insert x V \ S = insert x (V \ S) by ext a; by_cases e : a=x <;> simp [e,h],
        show (insert x (V \ S)).val = x ::ₘ (V \ S).val from
          Multiset.ndinsert_of_notMem (show x ∉ (V \ S).val from (show x ∉ V \ S from by simp [hx])),Multiset.map_cons]
end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

def pair (a b : ℕ) (f : M → M → ℝ) := P a (fun s => P b (f s))
def conv (n : ℕ) (f : M → M → ℝ) := ∑ a ∈ range (n+1), pair a (n-a) f
lemma swap (a b : ℕ) (f : M → M → ℝ) :
    pair a b f = pair b a (fun x y => f y x) := by
  simp only [pair,P,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma reflect (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ range (n+1), F a (n-a)) = ∑ a ∈ range (n+1), F (n-a) a := by
  rw [← sum_range_reflect (fun a => F a (n-a))]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    dsimp
    rw [Nat.sub_sub_self (by omega)]

lemma leftrec (n : ℕ) (f : M → M → ℝ) :
    (∑ a ∈ range (n+1), (a:ℝ) * pair a (n-a) f) =
    ∑ j ∈ Icc 1 n, conv (n-j) (fun x y => f (j ::ₘ x) y) := by
  let g (a j : ℕ) := pair (a-j) (n-a) (fun x y => f (j ::ₘ x) y)
  calc
    _ = ∑ a ∈ range (n+1), ∑ j ∈ Icc 1 n, if j ≤ a then g a j else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter, show (Icc 1 n).filter (fun j => j ≤ a) = Icc 1 a by
        ext j; have := mem_range.mp ha; simp; omega]
      exact prec a (fun x => P (n-a) (f x))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have h := (mem_Icc.mp hj).2
      rw [← sum_filter, show (range (n+1)).filter (fun a => j ≤ a) = Ico j (n+1) by
          ext a; simp [and_comm], sum_Ico_eq_sum_range,
          show n+1-j=n-j+1 by omega]
      unfold conv
      refine sum_congr rfl fun i _ => ?_
      dsimp [g]
      rw [Nat.add_sub_cancel_left,Nat.sub_sub]

lemma crec (n : ℕ) (f : M → M → ℝ) :
    (n:ℝ) * conv n f =
      ∑ j ∈ Icc 1 n, (conv (n-j) (fun x y => f (j ::ₘ x) y) +
        conv (n-j) (fun x y => f x (j ::ₘ y))) := by
  have r (m j : ℕ) : conv m (fun x y => f x (j ::ₘ y)) =
      conv m (fun x y => f y (j ::ₘ x)) := by
    unfold conv
    rw [reflect m (fun a b => pair a b (fun x y => f x (j ::ₘ y)))]
    exact sum_congr rfl fun a _ => swap _ _ _
  simp_rw [r]
  rw [sum_add_distrib,← leftrec n f,← leftrec n (fun x y => f y x)]
  rw [reflect n (fun a b => (a:ℝ)*pair a b (fun x y => f y x)), ← sum_add_distrib]
  unfold conv
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [swap (n-a) a, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp ha))]
  ring

lemma factor (n : ℕ) (f : M → M → ℝ) :
    P n (fun m => mark m f) = conv n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [conv,pair,Pzero,mark]
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)
    rw [prec,crec]
    refine sum_congr rfl fun j hj => ?_
    have := mem_Icc.mp hj
    rw [← ih (n-j) (by omega),← ih (n-j) (by omega)]
    simp only [P,splitMark,mul_add,sum_add_distrib]
end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

def ramp (δ : ℝ) (r : ℕ) (t : ℝ) := min 1 (max (((r:ℝ)+1)*δ-t) 0 / δ)
lemma ramp_sub {δ t : ℝ} (hd : 0 < δ) (r : ℕ) :
    ramp δ r t = max ((r+1:ℝ)*δ-t) 0 / δ - max ((r:ℝ)*δ-t) 0 / δ := by
  unfold ramp
  rw [← sub_div]
  rcases le_total t ((r:ℝ)*δ) with h|h
  · have e : 1 ≤ max (((r:ℝ)+1)*δ-t) 0 / δ :=
      (le_div_iff₀ hd).mpr (le_max_of_le_left (by linarith))
    rw [min_eq_left e,max_eq_left (by linarith),max_eq_left (by linarith)]
    field_simp
    ring
  · have e : max (((r:ℝ)+1)*δ-t) 0 / δ ≤ 1 :=
      (div_le_iff₀ hd).mpr (max_le (by linarith) (by linarith))
    rw [min_eq_right e,max_eq_right (sub_nonpos.mpr h),sub_zero]

lemma sum_ramp (m : ℕ) {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) :
    (∑ r : Fin m, ramp δ r t) = max ((m:ℝ)*δ-t) 0 / δ := by
  rw [Fin.sum_univ_eq_sum_range (fun r => ramp δ r t)]
  simp_rw [ramp_sub hd, ← Nat.cast_succ]
  rw [sum_range_sub (fun r : ℕ => max ((r:ℝ)*δ-t) 0 / δ)]
  simp [max_eq_right (neg_nonpos.mpr ht)]

def diff (n : ℕ) (δ : ℝ) (r l : ℕ) :=
  ramp δ r ((l:ℝ)/n) - ramp δ r (((l+1:ℕ):ℝ)/n)

lemma diff_nn (n : ℕ) {δ : ℝ} (hd : 0 < δ) (r l : ℕ) : 0 ≤ diff n δ r l := by
  refine sub_nonneg.mpr (min_le_min_left _ (div_le_div_of_nonneg_right
     (max_le_max ?_ le_rfl) hd.le))
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)) _

lemma diff_sum (n m : ℕ) {δ : ℝ} (hd : 0 < δ) (l : ℕ) :
    (∑ r : Fin m, diff n δ r l) ≤ (1 / n) / δ := by
  unfold diff
  rw [sum_sub_distrib,sum_ramp m hd (by positivity),sum_ramp m hd (by positivity),← sub_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [sub_le_iff_le_add]
  have h := le_max_left ((m:ℝ)*δ-(((l+1:ℕ):ℝ)/n)) 0
  push_cast at h ⊢
  rw [add_div] at h ⊢
  exact max_le (by linarith) (by positivity)

lemma diff_total (n m r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    (∑ l ∈ range m, diff n δ r l) ≤ 1 := by
  unfold diff
  rw [sum_range_sub' (fun l : ℕ => ramp δ r ((l:ℝ)/n))]
  exact sub_le_self _ (le_min zero_le_one (div_nonneg (le_max_right _ _) hd.le)) |>.trans (min_le_left _ _)

lemma wcs {m : ℕ} (a d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i, a i * d i)^2 ≤ (∑ i, d i) * ∑ i, (a i)^2 * d i := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (d i))
    (fun i => a i * Real.sqrt (d i))
  simp only [mul_pow, Real.sq_sqrt (hd _), show ∀ i, Real.sqrt (d i) * (a i * Real.sqrt (d i)) =
    a i * d i from fun i => by rw [mul_left_comm, Real.mul_self_sqrt (hd i)]] at h
  exact h
end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

def funRamp {m : ℕ} (n : ℕ) (δ : ℝ) (a : Fin m → ℝ) (l : ℕ) :=
  ∑ r, a r * ramp δ r ((l:ℝ)/n)

lemma energy {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (a : Fin m → ℝ) (N : ℕ) (hp : 0 < N) :
    (n:ℝ) * E N (funRamp n δ a) ≤ ∑ r, (a r)^2 / δ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [exact_E N hp.ne',mul_sum]
  calc
    _ ≤ ∑ l ∈ range N, (∑ r, (a r)^2 * diff n δ r l) / δ := by
      refine sum_le_sum fun l _ => ?_
      unfold funRamp
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub]
      have hs := wcs a (fun r => diff n δ r l) (fun r => diff_nn _ hd _ _)
      have hb : 0 ≤ ∑ r, (a r)^2 * diff n δ r l :=
        sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (diff_nn _ hd _ _)
      apply (mul_le_mul_of_nonneg_left (hs.trans
        (mul_le_mul_of_nonneg_right (diff_sum n m hd l) hb)) hn'.le).trans
      apply le_of_eq
      field_simp
    _ ≤ _ := by
      rw [← sum_div,sum_comm,← sum_div]
      refine div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) hd.le
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (diff_total n N r hd)

def mass {α : Type} (n : ℕ) (d : α → ℕ) (S : Finset α) :=
  ∑ x ∈ S, (d x : ℝ)/n

lemma mass_map {α : Type} (n : ℕ) (d : α → ℕ) (S : Finset α) :
    mass n d S = ((S.val.map d).sum : ℝ) / n := by
  unfold mass
  rw [← sum_div,← Nat.cast_sum]
  rfl

def peel {α : Type} [DecidableEq α] [Fintype α] (n : ℕ) (δ : ℝ)
    (d : α → ℕ) (U : Finset α) (r : ℕ) :=
  ∑ V : Finset α, if Disjoint V U then (-1:ℝ)^V.card * ramp δ r (mass n d V) else 0

lemma peel_id {α : Type} [DecidableEq α] [Fintype α] (n : ℕ) (δ : ℝ)
    (d : α → ℕ) (U : Finset α) {m : ℕ} (a : Fin m → ℝ) :
    (∑ r : Fin m, a r * peel n δ d U r) = A (Uᶜ.val.map d) (funRamp n δ a) := by
  rw [← as_labels]
  have h : (univ : Finset (Finset α)).filter (fun V => Disjoint V U) = Uᶜ.powerset := by
    ext S
    simp [Finset.disjoint_left,Finset.subset_iff]
  unfold peel
  simp_rw [← sum_filter,h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [mass_map]
  unfold funRamp
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

open scoped Classical
def box (i : ℕ) := Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
def hat (i a : ℕ) (t : ℝ) := if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
lemma hat_nn {i : ℕ} {t : ℝ} (h : t ∈ box i) (a : ℕ) : 0 ≤ hat i a t := by
  obtain ⟨h1,h2⟩ := h
  unfold hat
  split <;> linarith

def takeMark (n i a : ℕ) (L : ℝ) (s : M) :=
  if (∀ j ∈ s, L ≤ (j:ℝ)/n) ∧ (s.sum:ℝ)/n ∈ box i then hat i a ((s.sum:ℝ)/n) else 0
lemma mark_nn (n i a : ℕ) (L : ℝ) (s : M) : 0 ≤ takeMark n i a L s := by
  unfold takeMark
  split
  · rename_i h; exact hat_nn h.2 _
  · exact le_rfl

def score (n i a : ℕ) (L : ℝ) (v : ℕ) :=
  if (v:ℝ)/n ∈ box i then hat i a ((v:ℝ)/n) *
    ∑ p ∈ (univ : Finset (Nat.Partition v)).filter (fun p => ∀ j : ℕ, j ∈ p.parts → L ≤ (j:ℝ)/n),
      weight p.parts
  else 0

lemma get_score (n i a : ℕ) (L : ℝ) (v : ℕ) :
    P v (takeMark n i a L) = score n i a L v := by
  unfold P takeMark score
  simp only [Nat.Partition.parts_sum]
  by_cases h : (v:ℝ)/n ∈ box i
  · simp only [h,and_true,ite_true,mul_sum,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split <;> simp [mul_comm]
  · simp [h]

def partSum {m : ℕ} (n i b : ℕ) (L δ : ℝ) (a : Fin m → ℝ) (s : M) :=
  ∑ U : Finset ↥(marks s),
    if (∀ x ∈ U, L ≤ (len s x:ℝ)/n) ∧ mass n (len s) U ∈ box i then
      hat i b (mass n (len s) U) * (∑ r, a r * peel n δ (len s) U r)^2 else 0

lemma factSum {m : ℕ} (n i b : ℕ) (L δ : ℝ) (a : Fin m → ℝ) (s : M) :
    partSum n i b L δ a s = mark s (fun x y =>
      takeMark n i b L x * (A y (funRamp n δ a))^2) := by
  let V := (univ : Finset ↥(marks s))
  have h := as_fin (len s) V (fun x y => takeMark n i b L x * (A y (funRamp n δ a))^2)
  rw [show V = univ by rfl,stored,show (univ : Finset ↥(marks s)).powerset = univ by ext; simp only [mem_powerset,subset_univ,mem_univ]] at h
  rw [← h]
  unfold partSum
  refine sum_congr rfl fun U _ => ?_
  have he : (∀ j ∈ U.val.map (len s), L ≤ (j:ℝ)/n) ↔
      (∀ x ∈ U, L ≤ (len s x:ℝ)/n) := by
    constructor
    · exact fun H x hx => H _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro H j hj
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hj
      exact H x hx
  rw [sdiff_eq_inter_compl,univ_inter,peel_id,mass_map,takeMark]
  simp only [he,ite_mul,zero_mul]

lemma part_nn {m : ℕ} (n i b : ℕ) (L δ : ℝ) (a : Fin m → ℝ) (s : M) :
    0 ≤ partSum n i b L δ a s := by
  unfold partSum
  refine sum_nonneg fun U _ => ?_
  split
  · rename_i h; exact mul_nonneg (hat_nn h.2 _) (sq_nonneg _)
  · exact le_rfl

end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

lemma pair_cost {m n i : ℕ} (hn : 0 < n) (hi : i < 3420) (b : ℕ)
    (L : ℝ) {δ : ℝ} (hd : 0 < δ) (a : Fin m → ℝ) :
    (n:ℝ)*P n (partSum n i b L δ a) ≤
    (∑ v ∈ range (n+1), score n i b L v) * ∑ r, (a r)^2 / δ := by
  rw [show partSum n i b L δ a = _ from funext (factSum n i b L δ a), factor, conv,
    mul_sum,sum_mul]
  refine sum_le_sum fun v hv => ?_
  let z := fun x : M => takeMark n i b L x
  have ht : pair v (n-v) (fun x y => z x * (A y (funRamp n δ a))^2) =
      P v z * E (n-v) (funRamp n δ a) := by
    unfold pair P E
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,← get_score, mul_left_comm]
  change P v z * _ ≤ P v z * _
  by_cases hl : v < n
  · exact mul_le_mul_of_nonneg_left (energy hn hd a (n-v) (by omega))
      (sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _) (mark_nn _ _ _ _ _))
  · have e : v=n := by have := mem_range.mp hv; omega
    subst v
    have g : (n:ℝ)/n ∉ box i := by
      rw [div_self (by exact_mod_cast hn.ne')]
      intro h
      have h0 : (i:ℝ) < 3420 := by exact_mod_cast hi
      linarith [h.2]
    have h0 : P n z = 0 := by rw [show P n z = _ from get_score n i b L n,score,ite_eq_right g]
    rw [h0,zero_mul,zero_mul]

def trunc (n y : ℕ) (f : M → ℝ) :=
  ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
    ((n:ℝ)*weight p.parts)*f p.parts

lemma bound {m n i : ℕ} (hn : 0 < n) (hi : i < 3420) (b y : ℕ)
    (L : ℝ) {δ : ℝ} (hd : 0 < δ) (a : Fin m → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    trunc n y (fun Y => x * partSum n i b L δ a Y) ≤
    (∑ v ∈ range (n+1), score n i b L v) * (x * ∑ r, (a r)^2 / δ) := by
  calc
    _ ≤ ∑ p : Nat.Partition n, ((n:ℝ) * weight p.parts) * (x * partSum n i b L δ a p.parts) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (mul_nonneg (by positivity) (weight_nonneg _)) (mul_nonneg hx (part_nn _ _ _ _ _ _ _))
    _ = x * (n * P n (partSum n i b L δ a)) := by
      unfold P
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [mul_left_comm _ x (∑ r, (a r)^2 / δ)]
      exact mul_le_mul_of_nonneg_left (pair_cost hn hi b L hd a) hx

end
end HatLayers

open Finset TPLowSq
namespace HatLayers
noncomputable section

lemma outer {m n j : ℕ} (hn : 0 < n) (hj : j < 3420) (b y : ℕ)
    (L : ℝ) {δ : ℝ} (hd : 0 < δ) (a : M → Fin m → ℝ) (x : M → ℝ) (hx : ∀ s, 0 ≤ x s) :
    trunc n y (fun X => trunc n y (fun Y => x X * partSum n j b L δ (a X) Y)) ≤
    (∑ v ∈ range (n+1), score n j b L v) *
      trunc n y (fun X => x X * ∑ r, (a X r)^2 / δ) := by
  unfold trunc
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm _ ((n:ℝ) * weight p.parts)]
  exact mul_le_mul_of_nonneg_left (bound hn hj b y L hd (a p.parts) _ (hx _))
    (mul_nonneg (by positivity) (weight_nonneg _))

end
end HatLayers

open Finset
set_option maxHeartbeats 320000 in
theorem Conjectures.TwinPrimes.OddtwinHatModelLayers : (by
  classical
  exact
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let modelPair := fun (κ : ℝ) (n : ℕ) =>
      model κ n (fun X => model κ n (major n X))
    let marked := fun (n : ℕ) =>
      ∑ v ∈ Finset.range (n+1), if (v:ℝ)/n ∈ box j then
        hat j b ((v:ℝ)/n) * ∑ u ∈ (Finset.univ : Finset (Nat.Partition v)).filter
          (fun u => ∀ x : ℕ, x ∈ u.parts → cutY ≤ (x:ℝ)/n),
          ∏ x ∈ u.parts.toFinset, ((x:ℝ)^(u.parts.count x) * ((u.parts.count x).factorial:ℝ))⁻¹
        else 0
    let cost := fun (κ : ℝ) (n : ℕ) =>
      marked n * model κ n (fun X => PX n X * ∑ r : Fin m, (gate n X r)^2 / gap)
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, modelPair κ n ≤ cost κ n + ε) := by
  classical
  intro i j _ hji hi _ _ _ a b _ _ A B m hm ξ _ hξ _ labels wt y model box hat cutX cutY H gap height d alpha mass gate PX P major modelPair marked cost ε hε
  refine ⟨1,one_pos,fun κ _ _ => ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
  have d0 : 0 < cutX := sub_pos.mpr hξ
  have dg : 0 < gap := by
    unfold gap H
    positivity
  have px (X : Multiset ℕ) : 0 ≤ PX n X := by
    unfold PX
    refine sum_nonneg fun S _ => ?_
    split
    · rename_i h
      exact HatLayers.hat_nn (i:=i) (t:=mass n X S) h.2 a
    · exact le_rfl
  refine le_add_of_le_of_nonneg ?_ hε.le
  have hh := HatLayers.outer hn (hji.trans_lt hi) b (y κ n) cutY dg (gate n) (PX n) px
  have em : model κ n = HatLayers.trunc n (y κ n) := by rfl
  have emk : marked n = ∑ v ∈ range (n+1), HatLayers.score n j b cutY v := by
    unfold marked HatLayers.score
    refine sum_congr rfl fun v _ => ?_
    by_cases hw : (v:ℝ)/n ∈ box j
    · rw [ite_eq_left hw, ite_eq_left (show (v:ℝ)/n ∈ HatLayers.box j from hw)]
      rfl
    · rw [ite_eq_right hw, ite_eq_right (show (v:ℝ)/n ∉ HatLayers.box j from hw)]
  have ema (X Y : Multiset ℕ) :
      major n X Y = PX n X * HatLayers.partSum n j b cutY gap (gate n X) Y := by
    unfold major HatLayers.partSum
    refine congrArg (fun z : ℝ => PX n X * z) ?_
    refine sum_congr rfl fun U _ => ?_
    by_cases hu : (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
    · rw [ite_eq_left hu]
      split
      · rfl
      · rename_i he; exact (he hu).elim
    · rw [ite_eq_right hu]
      split
      · rename_i he; exact (hu he).elim
      · rfl
  unfold modelPair cost
  simp only [em,emk,show ∀ X, major n X = _ from fun X => funext (ema X)]
  exact hh
