import Mathlib

/-!
Binary relations of a five-net, directly from pairwise bijectivity.
Problem source: https://doi.org/10.1007/s10623-022-01149-6 (as recorded in the gap).
The coefficient at a point is obtained by summing the characters of weights
0, 1 and 2 on the even subspace. All the finite checks below are kernel proofs.
-/
namespace FiveNetProfiles
open Finset
abbrev L := Fin 10
abbrev I := Fin 5
abbrev X := L × L
abbrev Net := I → X → L
abbrev Sel := I → Finset L
abbrev F := ZMod 2

def Five (P : Net) : Prop :=
  ∀ i j : I, i ≠ j → Function.Bijective (fun x => (P i x, P j x))

def wt (P : Net) (S : Sel) (x : X) : ℕ :=
  (univ.filter (fun i : I => P i x ∈ S i)).card
def Rel (P : Net) (S : Sel) : Prop := ∀ x, Even (wt P S x)
def Triv (S : Sel) : Prop := ∀ i, S i = ∅ ∨ S i = univ
def mat (P : Net) : Matrix X (I × L) F :=
  fun x l => if P l.1 x = l.2 then 1 else 0

lemma even_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Even (univ.filter p).card ↔ (∑ i, if p i then (1:F) else 0) = 0 := by
  rw [sum_boole, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma ker (P : Net) (w : I × L → F) :
    w ∈ LinearMap.ker (mat P).mulVecLin ↔ ∀ x, (∑ i, w (i,P i x)) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mat, ite_mul]

def ind (S : Sel) : I × L → F := fun z => if z.2 ∈ S z.1 then 1 else 0
lemma indker (P : Net) (S : Sel) :
    ind S ∈ LinearMap.ker (mat P).mulVecLin ↔ Rel P S := by
  simp only [ker, ind, Rel, wt, even_sum]
def ext4 (v : Fin 4 → F) : I → F :=
  ![v 0, v 1, v 2, v 3, -(v 0 + v 1 + v 2 + v 3)]
def lift4 (P : Net) (v : Fin 4 → F) : LinearMap.ker (mat P).mulVecLin :=
  ⟨fun z => ext4 v z.1, by
    rw [ker]
    intro x
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change v 0 + (v 1 + (v 2 + (v 3 + -(v 0 + v 1 + v 2 + v 3)))) = 0
    abel⟩

lemma inj4 (P : Net) : Function.Injective (lift4 P) := by
  intro v w h
  funext i
  have he := congrFun (congrArg Subtype.val h) (i.castSucc, (0:L))
  fin_cases i <;> exact he

lemma im4 (P : Net) (v : LinearMap.ker (mat P).mulVecLin) :
    (∃ a, lift4 P a = v) ↔ ∀ i : I, ∀ u : L, v.val (i,u) = v.val (i,0) := by
  constructor
  · rintro ⟨a,rfl⟩ i u
    rfl
  intro h
  have hz := (ker P v.val).mp v.property (0,0)
  simp only [Fin.sum_univ_succ, h, Finset.univ_eq_empty, sum_empty, add_zero] at hz
  change v.val (0,0) + (v.val (1,0) + (v.val (2,0) + (v.val (3,0) + v.val (4,0)))) = 0 at hz
  refine ⟨fun j => v.val (j.castSucc,0), Subtype.ext ?_⟩
  funext ⟨i,u⟩
  change ext4 (fun j => v.val (j.castSucc,0)) i = v.val (i,u)
  rw [h i u]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change -(v.val (0,0) + v.val (1,0) + v.val (2,0) + v.val (3,0)) = v.val (4,0)
    apply neg_eq_of_add_eq_zero_left
    rw [add_comm]
    simpa only [add_assoc] using hz

lemma nontriv_iff (P : Net) : (¬ Function.Surjective (lift4 P)) ↔
    ∃ S : Sel, Rel P S ∧ ¬ Triv S := by
  constructor
  · intro h
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    let S : Sel := fun i => univ.filter fun u => v.val (i,u) = 1
    have hvec : ind S = v.val := by
      funext ⟨i,u⟩
      simp only [ind, S, mem_filter, mem_univ, true_and]
      have aux : ∀ z : F, (if z = 1 then 1 else 0) = z := by decide
      exact aux _
    refine ⟨S, (indker P S).mp (hvec.symm ▸ v.property), ?_⟩
    intro ht
    have hi : ∀ (i:I) (u:L), v.val (i,u) = v.val (i,0) := by
      intro i u
      rw [← hvec]
      rcases ht i with e | e <;> simp [ind,e]
    obtain ⟨a,ha⟩ := (im4 P v).mpr hi
    exact hv a ha
  · rintro ⟨S,h,hn⟩ hs
    let v : LinearMap.ker (mat P).mulVecLin := ⟨ind S, (indker P S).mpr h⟩
    have hv := (im4 P v).mp (hs v)
    apply hn
    intro i
    by_cases h0 : (0:L) ∈ S i
    · right
      ext u
      have hu := hv i u
      change ind S (i,u) = ind S (i,0) at hu
      simpa [ind,h0] using hu
    · left
      ext u
      have hu := hv i u
      change ind S (i,u) = ind S (i,0) at hu
      simpa [ind,h0] using hu

lemma rank_result (P : Net) :
    Module.finrank F (LinearMap.range (mat P).mulVecLin) ≤ 46 ∧
    (Module.finrank F (LinearMap.range (mat P).mulVecLin) ≤ 45 ↔
      ∃ S : Sel, Rel P S ∧ ¬ Triv S) := by
  classical
  have r := LinearMap.finrank_range_add_finrank_ker (mat P).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at r
  have cc : Fintype.card (I × L) = 50 := by simp [I,L]
  rw [cc] at r
  have h4 : Fintype.card (Fin 4 → F) = 2^4 := by simp [F,ZMod.card]
  have kc := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (mat P).mulVecLin)
  rw [show Fintype.card F = 2 from ZMod.card 2] at kc
  have hi := Fintype.card_le_of_injective _ (inj4 P)
  rw [h4,kc,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hi
  refine ⟨by omega, ?_⟩
  rw [← nontriv_iff]
  constructor
  · intro h hs
    have hc := Fintype.card_congr (Equiv.ofBijective _ ⟨inj4 P,hs⟩)
    rw [h4,kc] at hc
    have hh : Module.finrank F (LinearMap.ker (mat P).mulVecLin) ≤ 4 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc.ge
    omega
  · intro h
    have hc := Fintype.card_lt_of_injective_not_surjective _ (inj4 P) h
    rw [h4,kc,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hc
    omega


def d (S : Sel) (i : I) (u : L) : ℕ := if u ∈ S i then 1 else 0
def t (S : Sel) := ∑ i, (S i).card
def pairs (v : I → ℕ) := ∑ i : I, ∑ j : I, if i < j then v i * v j else 0
def pSum (S : Sel) := pairs fun i => (S i).card

lemma coord {P : Net} (h : Five P) {i j : I} (hij : i ≠ j) (f g : L → ℕ) :
    (∑ x : X, f (P i x) * g (P j x)) = (∑ u, f u) * ∑ v, g v := by
  let e : X ≃ L × L := Equiv.ofBijective _ (h i j hij)
  calc
    _ = ∑ z : L × L, f z.1 * g z.2 := e.sum_comp (fun z => f z.1 * g z.2)
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

lemma single {P : Net} (h : Five P) (i : I) (f : L → ℕ) :
    (∑ x : X, f (P i x)) = 10 * ∑ u, f u := by
  obtain ⟨j, hj⟩ := exists_ne i
  simpa [L,mul_comm] using coord h hj.symm f (fun _ => 1)

lemma dsum (S : Sel) (i : I) : ∑ u : L, d S i u = (S i).card := by
  simp [d]

lemma wsum (P : Net) (S : Sel) (x : X) : wt P S x = ∑ i, d S i (P i x) := by
  simp only [wt, d, card_filter]

lemma wtot {P : Net} (h : Five P) (S : Sel) :
    (∑ x, wt P S x) = 10 * t S := by
  simp_rw [wsum]
  rw [sum_comm]
  simp_rw [single h _ (d S _), dsum]
  rw [t, mul_sum]

lemma ptot {P : Net} (h : Five P) (S : Sel) :
    (∑ x : X, pairs (fun i => d S i (P i x))) = pSum S := by
  unfold pSum pairs
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_irrel]
  split_ifs with hij
  · rw [coord h hij.ne (d S i) (d S j), dsum, dsum]
  · exact sum_const_zero

lemma ws {P : Net} {S : Sel} (hr : Rel P S) (x : X) :
    wt P S x = 0 ∨ wt P S x = 2 ∨ wt P S x = 4 := by
  have hh := Nat.even_iff.mp (hr x)
  have hw : wt P S x ≤ 5 := by
    simpa [wt,I] using card_le_univ (univ.filter (fun i : I => P i x ∈ S i))
  omega

lemma psq (v : I → ℕ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    2 * pairs v + (∑ i, v i) = (∑ i, v i)^2 := by
  have e (i : I) : v i ^ 2 = v i := by rcases hv i with hi|hi <;> simp [hi]
  simp [pairs, I, Fin.sum_univ_succ]
  nlinarith only [e 0,e 1,e 2,e 3,e 4]

def zeroes (P : Net) (S : Sel) := (univ.filter fun x => wt P S x = 0).card
lemma moments {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) :
    4 * zeroes P S + 25 * t S = 400 + pSum S := by
  have pt (x : X) :
      4 * (if wt P S x = 0 then 1 else 0) + 3 * wt P S x =
        4 + pairs (fun i => d S i (P i x)) + wt P S x / 2 := by
    have e := psq (fun i => d S i (P i x)) (by intro i; unfold d; split <;> simp)
    rw [← wsum] at e
    rcases ws hr x with he|he|he <;> rw [he] at e ⊢ <;> norm_num at e ⊢ <;> omega
  have pt' (x : X) :
      8 * (if wt P S x = 0 then 1 else 0) + 5 * wt P S x =
        8 + 2 * pairs (fun i => d S i (P i x)) := by
    have e := pt x
    have := Nat.even_iff.mp (hr x)
    omega
  have e := sum_congr (s₁ := (univ : Finset X)) rfl (fun x _ => pt' x)
  simp only [sum_add_distrib, ← mul_sum, wtot h, ptot h, sum_const, card_univ,
    smul_eq_mul, ← card_filter] at e
  rw [show Fintype.card X = 100 by simp [X,L]] at e
  unfold zeroes
  omega

lemma lineSum {P : Net} (h : Five P) (S : Sel) (a : I) (u : L) :
    (∑ x : X, if P a x = u then wt P S x else 0) + (S a).card =
      t S + 10 * d S a u := by
  let f := fun v : L => if v = u then 1 else (0:ℕ)
  have hh (i : I) :
      (∑ x : X, f (P a x) * d S i (P i x)) + (if a = i then (S a).card else 0) =
      (S i).card + (if a = i then 10 * d S a u else 0) := by
    by_cases he : a = i
    · subst i
      have hsingle := single h a (fun v => f v * d S a v)
      simp [f,ite_mul] at hsingle
      simp [f,ite_mul,hsingle,add_comm]
    · rw [coord h he, dsum]
      simp [he,f]
  have e := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => hh i)
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at e
  simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← wsum] at e
  simpa only [t,f,ite_mul,one_mul,zero_mul] using e

lemma lineCount {P : Net} (h : Five P) (a : I) (u : L) :
    (∑ x : X, if P a x = u then 1 else (0:ℕ)) = 10 := by
  simpa using single h a (fun v => if v = u then 1 else 0)

lemma selected {P : Net} {S : Sel} (h : Five P) (hr : Rel P S)
    (a : I) (u : L) (hu : u ∈ S a) :
    2 * (univ.filter (fun x : X => P a x = u ∧ wt P S x = 4)).card +
      10 + (S a).card = t S := by
  have e (x : X) :
      (if P a x = u then wt P S x else 0) =
        2 * (if P a x = u ∧ wt P S x = 4 then 1 else 0) +
        2 * (if P a x = u then 1 else 0) := by
    by_cases hx : P a x = u
    · have hp : 0 < wt P S x := card_pos.mpr ⟨a, by simp [hx,hu]⟩
      rcases ws hr x with he|he|he
      · omega
      · simp [hx,he]
      · simp [hx,he]
    · simp [hx]
  have he := lineSum h S a u
  simp only [e, sum_add_distrib, ← mul_sum, lineCount h, d, hu, ite_true,
    ← card_filter] at he
  omega

lemma sameParity {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) (i : I) :
    (S i).card % 2 = t S % 2 := by
  have he := lineSum h S i 0
  have ee : Even (∑ x : X, if P i x = 0 then wt P S x else 0) := by
    rw [even_iff_two_dvd]
    refine dvd_sum fun x _ => ?_
    split
    · exact even_iff_two_dvd.mp (hr _)
    · exact dvd_zero _
  rw [Nat.even_iff] at ee
  omega


lemma ps_par {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) :
    pSum S % 2 = 0 := by
  have k (i j : I) : ((S i).card * (S j).card) % 2 = (t S * t S) % 2 := by
    rw [Nat.mul_mod, sameParity h hr i, sameParity h hr j, ← Nat.mul_mod]
  have q : pSum S % 2 = (pairs (fun _ => t S)) % 2 := by
    unfold pSum pairs
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun i : I =>
      ∑ j : I, if i < j then t S * t S else 0)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun j : I =>
      if i < j then t S * t S else 0)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split
    · exact k _ _
    · rfl
  rw [q]
  simp [pairs,I,Fin.sum_univ_succ]
  omega

lemma even_sizes {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) :
    ∀ i : I, Even (S i).card := by
  have e := moments h hr
  have k := ps_par h hr
  intro i
  rw [Nat.even_iff, sameParity h hr i]
  omega

lemma modFour {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) :
    t S % 4 = 0 := by
  have h4 : 4 ∣ pSum S := by
    unfold pSum pairs
    apply dvd_sum
    intro i _
    apply dvd_sum
    intro j _
    split
    · exact Nat.mul_dvd_mul (even_iff_two_dvd.mp (even_sizes h hr i))
        (even_iff_two_dvd.mp (even_sizes h hr j))
    · exact dvd_zero _
  have e := moments h hr
  omega

def fl (S : Sel) (C : Finset I) : Sel :=
  fun i => if i ∈ C then univ \ S i else S i
lemma relFl {P : Net} {S : Sel} (hr : Rel P S) {C : Finset I} (he : Even C.card) :
    Rel P (fl S C) := by
  intro x
  rw [wt, even_sum]
  have ec : (∑ i, if i ∈ C then (1:F) else 0) = 0 := by
    rw [← even_sum]
    simpa using he
  have es := hr x
  rw [wt,even_sum] at es
  have hsum := congrArg₂ (· + ·) ec es
  rw [← sum_add_distrib, add_zero] at hsum
  refine Eq.trans ?_ hsum
  refine sum_congr rfl fun i _ => ?_
  by_cases hc : i ∈ C <;> by_cases hm : P i x ∈ S i <;>
    simp [fl,hc,hm]
  decide

lemma relPerm {P : Net} {S : Sel} (hr : Rel P S) (σ : Equiv.Perm I) :
    Rel (fun i => P (σ i)) (fun i => S (σ i)) := by
  intro x
  have es := hr x
  rw [wt, even_sum] at es ⊢
  exact (Equiv.sum_comp σ (fun i => if P i x ∈ S i then (1:F) else 0)).trans es

lemma flfl (S : Sel) (C : Finset I) : fl (fl S C) C = S := by
  funext i
  ext u
  by_cases hc : i ∈ C <;> simp [fl,hc]

lemma trFl {S : Sel} (ht : Triv S) (C : Finset I) : Triv (fl S C) := by
  intro i
  by_cases hc : i ∈ C <;> rcases ht i with hi|hi <;> simp [fl,hc,hi]

lemma flCard (S : Sel) (C : Finset I) (i : I) :
    (fl S C i).card = if i ∈ C then 10 - (S i).card else (S i).card := by
  unfold fl
  split
  · rw [card_sdiff_of_subset (subset_univ _)]
    simp [L]
  · rfl

lemma cardL (s : Finset L) : s.card ≤ 10 := by
  simpa [L] using card_le_univ s

def patt (P : Net) (S : Sel) (b : I → Bool) : ℕ :=
  (univ.filter (fun x : X => ∀ i : I, decide (P i x ∈ S i) = b i)).card

def bits (b : I → Bool) : Finset I := univ.filter fun i => b i = true
lemma zFl (P : Net) (S : Sel) (b : I → Bool) :
    (univ.filter fun x => wt P (fl S (bits b)) x = 0).card = patt P S b := by
  unfold patt
  congr 1
  ext x
  rw [mem_filter,mem_filter, wt,card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ,true_and]
  constructor
  · intro h i
    have hi := h (x := i) trivial
    cases hb : b i <;> simpa [fl,bits,hb] using hi
  · intro h i _
    have hi := h i
    cases hb : b i <;> simp [fl,bits,hb] <;> simpa [hb] using hi

lemma existsMask (S : Sel) :
    ∃ C : Finset I, Even C.card ∧
      ∀ i : I, i ≠ 4 → (fl S C i).card = min (S i).card (10 - (S i).card) := by
  let A := univ.filter fun i : I => i ≠ 4 ∧ 5 < (S i).card
  have na : (4:I) ∉ A := by simp [A]
  let C := if Even A.card then A else insert 4 A
  have hc : Even C.card := by
    unfold C
    split_ifs with he
    · exact he
    · rw [card_insert_of_notMem na,Nat.even_iff]
      rw [Nat.even_iff] at he
      omega
  refine ⟨C,hc,?_⟩
  intro i hi
  have hh : i ∈ C ↔ 5 < (S i).card := by
    unfold C
    split <;> simp [A,hi]
  rw [flCard, if_congr hh rfl rfl]
  split <;> omega

def sign (b : Bool) : ℤ := if b then -1 else 1

lemma character (P : Net) (S : Sel) (h : Five P) (hr : Rel P S) (b : I → Bool)
    (he : Even (bits b).card) :
    let g : I → ℤ := fun i => 5 - (S i).card
    16 * (patt P S b : ℤ) =
      100 + 20 * (∑ i : I, (if b i then (-1 : ℤ) else 1) * g i) +
      4 * (∑ i : I, ∑ j : I, if i < j then
        (if b i = b j then (1 : ℤ) else -1) * g i * g j else 0) := by
  intro g
  let T := fl S (bits b)
  have e : 4 * (patt P S b : ℤ) + 25 * (t T : ℤ) = 400 + (pSum T : ℤ) := by
    rw [← zFl]
    exact_mod_cast moments h (relFl hr he)
  have hs (i : I) : ((T i).card : ℤ) = 5 - sign (b i) * g i := by
    have hc := cardL (S i)
    unfold T
    rw [flCard]
    cases hi : b i <;> simp [bits,hi,g,sign]
    omega
  have hb (i j : I) :
      (if b i = b j then (1:ℤ) else -1) = sign (b i) * sign (b j) := by
    cases b i <;> cases b j <;> decide
  have f : 16 * (patt P S b : ℤ) =
      100 + 20 * (∑ i : I, sign (b i) * g i) +
      4 * (∑ i : I, ∑ j : I, if i < j then
        (if b i = b j then (1 : ℤ) else -1) * g i * g j else 0) := by
    simp_rw [hb]
    simp [t,pSum,pairs,I,Fin.sum_univ_succ,hs] at e ⊢
    linear_combination 4 * e
  exact f

def Canon (a b c d e : ℕ) : Prop :=
  (a,b,c,d,e) = (0,4,4,4,4) ∨
  (a,b,c,d,e) = (2,2,2,4,6) ∨
  (a,b,c,d,e) = (2,2,4,4,4) ∨
  (a,b,c,d,e) = (2,4,4,4,6) ∨
  (a,b,c,d,e) = (4,4,4,4,4)

lemma arith (a b c d e : ℕ) (ha : Even a) (hb : Even b) (hc : Even c)
    (hd : Even d) (he : Even e) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (hd' : d + e ≤ 10) (hl : 10 ≤ a+b+c+d)
    (ht : (a+b+c+d+e) % 4 = 0)
    (hbad : a = 0 → b = 2 → c = 4 → d = 4 → e = 6 → False) :
    Canon a b c d e := by
  simp only [Nat.even_iff] at ha hb hc hd he
  have eqd : d = 4 := by omega
  have eqe : e = 4 ∨ e = 6 := by omega
  have eqc : c = 2 ∨ c = 4 := by omega
  subst d
  rcases eqe with rfl | rfl
  · rcases eqc with rfl | rfl
    · omega
    · have hh : (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 4) := by omega
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Canon]
  · rcases eqc with rfl | rfl
    · have ea : a = 2 := by omega
      have eb : b = 2 := by omega
      simp [Canon,ea,eb]
    · have hh : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 4) := by omega
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hbad rfl rfl rfl rfl rfl).elim
      · simp [Canon]

lemma good {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) (hnt : ¬ Triv S)
    (hab : (S 0).card ≤ (S 1).card) (hbc : (S 1).card ≤ (S 2).card)
    (hcd : (S 2).card ≤ (S 3).card) (hde : (S 3).card ≤ (S 4).card)
    (hde' : (S 3).card + (S 4).card ≤ 10)
    (hbad : (S 0).card = 0 → (S 1).card = 2 → (S 2).card = 4 →
      (S 3).card = 4 → (S 4).card = 6 → False) :
    Canon (S 0).card (S 1).card (S 2).card (S 3).card (S 4).card := by
  have hp : 0 < (S 4).card := by
    by_contra! hn
    apply hnt
    intro i
    left
    rw [← card_eq_zero]
    have z0 : (S 0).card = 0 := by omega
    have z1 : (S 1).card = 0 := by omega
    have z2 : (S 2).card = 0 := by omega
    have z3 : (S 3).card = 0 := by omega
    have z4 : (S 4).card = 0 := by omega
    fin_cases i
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
  obtain ⟨u,hu⟩ := card_pos.mp hp
  have hline := selected h hr 4 u hu
  have hm := modFour h hr
  have et : t S = (S 0).card + (S 1).card + (S 2).card + (S 3).card + (S 4).card := by
    simp [t,I,Fin.sum_univ_succ,add_assoc]
  rw [et] at hm hline
  exact arith _ _ _ _ _ (even_sizes h hr 0) (even_sizes h hr 1) (even_sizes h hr 2)
    (even_sizes h hr 3) (even_sizes h hr 4) hab hbc hcd hde hde' (by omega) hm hbad

/-- For 02446, the pattern 11000 would have multiplicity minus one. -/
lemma impossible {P : Net} {S : Sel} (h : Five P) (hr : Rel P S)
    (ha : (S 0).card = 0) (hb : (S 1).card = 2) (hc : (S 2).card = 4)
    (hd : (S 3).card = 4) (he : (S 4).card = 6) : False := by
  have z := moments h (relFl hr (C := {0,1}) (by decide))
  norm_num [t,pSum,pairs,Fin.sum_univ_succ,I,flCard,ha,hb,hc,hd,he] at z

lemma normalize {P : Net} {S : Sel} (h : Five P) (hr : Rel P S) (ht : ¬ Triv S) :
    ∃ (σ : Equiv.Perm I) (C : Finset I), Even C.card ∧
      let T := fl (fun i => S (σ i)) C
      Rel (fun i => P (σ i)) T ∧ ¬ Triv T ∧
      Canon (T 0).card (T 1).card (T 2).card (T 3).card (T 4).card := by
  let m : I → ℕ := fun i => min (S i).card (10 - (S i).card)
  let σ := Tuple.sort m
  have hσ : Monotone (fun i => m (σ i)) := Tuple.monotone_sort m
  let Q := fun i => P (σ i)
  let R := fun i => S (σ i)
  obtain ⟨C,hC,hc⟩ := existsMask R
  let T := fl R C
  have hq : Five Q := by
    intro i j hij
    exact h _ _ (σ.injective.ne hij)
  have hr' : Rel Q T := relFl (relPerm hr σ) hC
  have hn : ¬ Triv T := by
    intro hn
    have hw : Triv R := by simpa only [T,flfl] using trFl hn C
    apply ht
    intro i
    simpa only [R,Equiv.apply_symm_apply] using hw (σ.symm i)
  refine ⟨σ,C,hC,hr',hn,?_⟩
  have hm (i : I) (hi : i ≠ 4) : (T i).card = m (σ i) := hc i hi
  have hl : (T 3).card ≤ min (T 4).card (10 - (T 4).card) := by
    rw [hm 3 (by decide)]
    have hb : m (σ 3) ≤ m (σ 4) := hσ (show (3:I) ≤ 4 by decide)
    refine hb.trans ?_
    change min (R 4).card (10 - (R 4).card) ≤ min (fl R C 4).card (10 - (fl R C 4).card)
    rw [flCard]
    have := cardL (R 4)
    split <;> omega
  have he := cardL (T 4)
  apply good hq hr' hn
  · rw [hm 0 (by decide), hm 1 (by decide)]
    exact hσ (show (0:I) ≤ 1 by decide)
  · rw [hm 1 (by decide), hm 2 (by decide)]
    exact hσ (show (1:I) ≤ 2 by decide)
  · rw [hm 2 (by decide), hm 3 (by decide)]
    exact hσ (show (2:I) ≤ 3 by decide)
  · omega
  · omega
  · exact impossible hq hr'

end FiveNetProfiles

open FiveNetProfiles in
theorem Conjectures.MolsTen.FiveNetF2RankAndFiveProfileClassification : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let IncMat : Net → Matrix Grid (Fin 5 × Letter) (ZMod 2) :=
    fun P x l => if P l.1 x = l.2 then 1 else 0
  let IsRel : Net → (Fin 5 → Finset Letter) → Prop :=
    fun P S => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card
  let TrivialRel : (Fin 5 → Finset Letter) → Prop :=
    fun S => ∀ i : Fin 5, S i = ∅ ∨ S i = Finset.univ
  let PtTypeCnt : Net → (Fin 5 → Finset Letter) → (Fin 5 → Bool) → ℕ :=
    fun P S b =>
      (Finset.univ.filter (fun x : Grid => ∀ i : Fin 5, decide (P i x ∈ S i) = b i)).card
  exact
    ∀ P : Net, Five P →
      (Module.finrank (ZMod 2) (LinearMap.range (IncMat P).mulVecLin) ≤ 46 ∧
       (Module.finrank (ZMod 2) (LinearMap.range (IncMat P).mulVecLin) ≤ 45 ↔
         ∃ S : (Fin 5 → Finset Letter), IsRel P S ∧ ¬ TrivialRel S) ∧
       (∀ (S : Fin 5 → Finset Letter) (b : Fin 5 → Bool),
         IsRel P S →
         Even (Finset.univ.filter (fun i : Fin 5 => b i = true)).card →
         let g : Fin 5 → ℤ := fun i => 5 - ((S i).card : ℤ)
         16 * (PtTypeCnt P S b : ℤ) =
           100 + 20 * (∑ i : Fin 5, (if b i then (-1 : ℤ) else 1) * g i) +
           4 * (∑ i : Fin 5, ∑ j : Fin 5,
             if i < j then (if b i = b j then (1 : ℤ) else -1) * g i * g j else 0)) ∧
       (∀ S : Fin 5 → Finset Letter,
         IsRel P S → ¬ TrivialRel S →
         (∀ i : Fin 5, Even (S i).card) ∧
         (∀ (a : Fin 5) (u : Letter), u ∈ S a →
           2 * (Finset.univ.filter (fun x : Grid =>
             P a x = u ∧
             (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 4)).card +
             10 + (S a).card = ∑ i : Fin 5, (S i).card) ∧
         (∃ (σ : Equiv.Perm (Fin 5)) (C : Finset (Fin 5)),
           Even C.card ∧
           let S' : Fin 5 → Finset Letter := fun i =>
             if i ∈ C then Finset.univ \ S (σ i) else S (σ i)
           IsRel (fun i => P (σ i)) S' ∧
           ¬ TrivialRel S' ∧
           (((S' 0).card, (S' 1).card, (S' 2).card, (S' 3).card, (S' 4).card) = (0, 4, 4, 4, 4) ∨
            ((S' 0).card, (S' 1).card, (S' 2).card, (S' 3).card, (S' 4).card) = (2, 2, 2, 4, 6) ∨
            ((S' 0).card, (S' 1).card, (S' 2).card, (S' 3).card, (S' 4).card) = (2, 2, 4, 4, 4) ∨
            ((S' 0).card, (S' 1).card, (S' 2).card, (S' 3).card, (S' 4).card) = (2, 4, 4, 4, 6) ∨
            ((S' 0).card, (S' 1).card, (S' 2).card, (S' 3).card, (S' 4).card) = (4, 4, 4, 4, 4)))))) := by
  dsimp only
  intro P h
  have hp : FiveNetProfiles.Five P := h
  refine ⟨(rank_result P).1,(rank_result P).2,?_,?_⟩
  · intro S b hr he
    exact character P S hp hr b he
  · intro S hr hn
    exact ⟨even_sizes hp hr, selected hp hr, normalize hp hr hn⟩
