import Mathlib

namespace FiveCodes19

open Finset
open scoped Classical
noncomputable section

abbrev Grid : Type := (Fin 10 × Fin 10)
abbrev Letter : Type := Fin 10
abbrev Net : Type := Fin 5 → Grid → Letter
def Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
def Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
def IncMat : Net → Matrix Grid (Fin 5 × Letter) (ZMod 2) :=
    fun P x l => if P l.1 x = l.2 then 1 else 0
def IsRel : Net → (Fin 5 → Finset Letter) → Prop :=
    fun P S => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card
def TrivialRel : (Fin 5 → Finset Letter) → Prop :=
    fun S => ∀ i : Fin 5, S i = ∅ ∨ S i = Finset.univ
def PtTypeCnt : Net → (Fin 5 → Finset Letter) → (Fin 5 → Bool) → ℕ :=
    fun P S b =>
      (Finset.univ.filter (fun x : Grid => ∀ i : Fin 5, decide (P i x ∈ S i) = b i)).card

abbrev Table := Fin 5 → Finset Letter

def sg (u : Bool) : ℤ := if u then -1 else 1
def mark (P : Net) (S : Table) (x : Grid) (i : Fin 5) := decide (P i x ∈ S i)
def wt (S : Table) (i : Fin 5) : ℤ := 5 - (S i).card
def cnt (P : Net) (S : Table) (x : Grid) := (univ.filter (fun i => P i x ∈ S i)).card

theorem pair {P : Net} (h : Five P) (i j : Fin 5) (ne : i ≠ j)
    {R : Type} [CommSemiring R] (f : Letter → R) (g : Letter → R)
    :
    ∑ x, f (P i x) * g (P j x) = (∑ a, f a) * ∑ b, g b := by
  let e : Grid ≃ Letter × Letter := Equiv.ofBijective _ (h i j ne)
  have eq := Fintype.sum_equiv e (fun x => f (P i x) * g (P j x))
    (fun q => f q.1 * g q.2) (fun _ => rfl)
  rw [eq, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem single {P : Net} (h : Five P) (i : Fin 5)
    {R : Type} [CommSemiring R] (f : Letter → R) :
    ∑ x, f (P i x) = 10 * ∑ a, f a := by
  obtain ⟨j,hj⟩ := exists_ne i
  simpa [Letter, mul_comm] using pair h i j (Ne.symm hj) f (fun _ => 1)

theorem parity {ι : Type} [Fintype ι] (b : ι → Bool) :
    (∏ i, sg (b i)) = 1 ↔ Even (univ.filter fun i => b i = true).card := by
  rw [show (∏ i, sg (b i)) = (-1 : ℤ) ^ (univ.filter fun i => b i = true).card by
    simp only [sg, ← prod_filter, prod_const]]
  exact neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide)

theorem prodMark (P : Net) (S : Table) (x : Grid) :
    (∏ i, sg (mark P S x i)) = 1 ↔ Even (cnt P S x) := by
  simpa [mark,cnt] using parity (mark P S x)

theorem matchPoly (v : Fin 5 → Bool) (h : ∏ i, sg (v i) = 1) :
    (if ∀ i, v i = false then (16 : ℤ) else 0) =
    1 + (∑ i, sg (v i)) +
      ∑ i, ∑ j, if i < j then sg (v i) * sg (v j) else 0 := by
  have aux : ∀ a b c d e : Bool,
      let u : Fin 5 → Bool := ![a,b,c,d,e]
      (∏ i, sg (u i)) = 1 →
      (if ∀ i, u i = false then (16 : ℤ) else 0) =
      1 + (∑ i, sg (u i)) +
        ∑ i, ∑ j, if i < j then sg (u i) * sg (u j) else 0 := by
    decide +kernel
  have E : v = ![v 0,v 1,v 2,v 3,v 4] := by funext i; fin_cases i <;> rfl
  exact E.symm ▸ (aux (v 0) (v 1) (v 2) (v 3) (v 4) (by rw [← E]; exact h))

theorem ssum (S : Table) (i : Fin 5) :
    ∑ a : Letter, sg (decide (a ∈ S i)) = 2 * wt S i := by
  have he (a : Letter) : sg (decide (a ∈ S i)) = 1 - 2 * (if a ∈ S i then 1 else 0) := by
    by_cases ha : a ∈ S i <;> simp [sg,ha]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [wt, Letter]
  ring


theorem sgxor (a b : Bool) : sg (a ^^ b) = sg a * sg b := by
  cases a <;> cases b <;> decide

theorem sgprod (a b : Bool) : sg a * sg b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> decide

theorem spectrum (P : Net) (h : Five P) (S : Table) (b : Fin 5 → Bool)
    (hs : IsRel P S) (hb : Even (univ.filter fun i => b i = true).card) :
    16 * (PtTypeCnt P S b : ℤ) =
      100 + 20 * (∑ i, sg (b i) * wt S i) +
      4 * (∑ i, ∑ j, if i < j then (if b i = b j then (1 : ℤ) else -1) * wt S i * wt S j else 0) := by
  let f (i : Fin 5) (a : Letter) := sg (decide (a ∈ S i)) * sg (b i)
  have sf (i : Fin 5) : ∑ a, f i a = 2 * wt S i * sg (b i) := by
    unfold f
    rw [← sum_mul, ssum]
  have hx (x : Grid) :
      (if ∀ i, decide (P i x ∈ S i) = b i then (16 : ℤ) else 0) =
      1 + (∑ i, f i (P i x)) +
        ∑ i, ∑ j, if i < j then f i (P i x) * f j (P j x) else 0 := by
    let v i := mark P S x i ^^ b i
    have hp : ∏ i, sg (v i) = 1 := by
      simp only [v, sgxor, Finset.prod_mul_distrib, (prodMark P S x).mpr (hs x),
        (parity b).mpr hb, one_mul]
    have hv (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
    simpa only [v, sgxor, hv, f, mark] using matchPoly v hp
  have h₁ : (∑ x, ∑ i, f i (P i x)) = 20 * ∑ i, sg (b i) * wt S i := by
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [single h i, sf]
    ring
  have h₂ : (∑ x, ∑ i, ∑ j, if i < j then f i (P i x) * f j (P j x) else 0) =
      4 * ∑ i, ∑ j, if i < j then (if b i = b j then (1 : ℤ) else -1) * wt S i * wt S j else 0 := by
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, pair h i j hij.ne, sf, ← sgprod]
      ring
    · simp [hij]
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => hx x)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib,
    h₁, h₂] at eq
  simpa [PtTypeCnt, Grid] using eq

theorem lineSum {P : Net} (h : Five P) (S : Table) (a : Fin 5) (u : Letter) :
    (∑ x, (if P a x = u then 1 else 0) * cnt P S x) + (S a).card =
    (∑ i, (S i).card) + (if u ∈ S a then 10 else 0) := by
  let d (v : Letter) : ℕ := if v = u then 1 else 0
  let f (i : Fin 5) (v : Letter) : ℕ := if v ∈ S i then 1 else 0
  have hc (x : Grid) : cnt P S x = ∑ i, f i (P i x) := by simp [cnt, f]
  have hi (i : Fin 5) :
      (∑ x, d (P a x) * f i (P i x)) + (if i = a then (S a).card else 0) =
      (S i).card + (if i = a then (if u ∈ S a then 10 else 0) else 0) := by
    by_cases he : i = a
    · subst i
      rw [single h a (fun v => d v * f a v)]
      simp [d, f, add_comm]
    · rw [pair h a i (Ne.symm he)]
      simp [d,f,he]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hi i)
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at e
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at e
  simp_rw [hc, Finset.mul_sum]
  exact e

theorem lineFour {P : Net} (h : Five P) (S : Table) (hs : IsRel P S)
    (a : Fin 5) (u : Letter) (hu : u ∈ S a) :
    2 * (univ.filter (fun x => P a x = u ∧ cnt P S x = 4)).card +
      10 + (S a).card = ∑ i, (S i).card := by
  have hx (x : Grid) :
      (if P a x = u then 1 else 0) * cnt P S x =
        2 * (if P a x = u then 1 else 0) +
        2 * (if P a x = u ∧ cnt P S x = 4 then 1 else 0) := by
    by_cases ha : P a x = u
    · have hpos : 0 < cnt P S x :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha.symm ▸ hu⟩⟩
      have hle : cnt P S x ≤ 5 := by
        simpa [cnt] using card_le_univ (univ.filter (fun i => P i x ∈ S i))
      obtain ⟨k,hk⟩ : Even (cnt P S x) := hs x
      simp only [ha, true_and, ↓reduceIte, one_mul]
      split <;> omega
    · simp [ha]
  have he := lineSum h S a u
  simp_rw [hx] at he
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    single h a (fun v => if v = u then (1 : ℕ) else 0)] at he
  simp [hu] at he
  omega


def S22444 : Fin 5 → Finset Letter :=
    ![({0, 1} : Finset Letter), {0, 1}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}]
def NormProfile22444 : Net → Prop := fun P =>
    Five P ∧
    (∀ x : Grid, P 0 x = x.1 ∧ P 1 x = x.2) ∧
    IsRel P S22444 ∧
    (4 ≤ (P 2 (0, 0)).val ∧ 4 ≤ (P 3 (0, 0)).val ∧ 4 ≤ (P 4 (0, 0)).val) ∧
    (4 ≤ (P 2 (0, 1)).val ∧ P 3 (0, 1) = 0 ∧ P 4 (0, 1) = 0) ∧
    (P 2 (1, 0) = 0 ∧ 4 ≤ (P 3 (1, 0)).val ∧ P 4 (1, 0) = 1) ∧
    (P 2 (1, 1) = 1 ∧ P 3 (1, 1) = 1 ∧ 4 ≤ (P 4 (1, 1)).val) ∧
    (P 2 (0, 2) = 2 ∧ P 3 (0, 2) = 2 ∧ P 4 (0, 2) = 2) ∧
    (P 2 (2, 0) = 3 ∧ P 3 (2, 0) = 3 ∧ P 4 (2, 0) = 3)


theorem quadrant (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) :
    ((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (0, 4, 4, 4, 4) →
        PtTypeCnt P S ![false, true, true, true, true] = 4 ∧
        ∀ (a : Fin 5), a ≠ 0 → ∀ u : Letter,
          (u ∈ S a →
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 4)).card = 1) ∧
          (u ∉ S a →
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 0)).card = 4 ∧
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 2)).card = 6) := by
  intro hsz
  simp only [Prod.mk.injEq] at hsz
  obtain ⟨h0,h1,h2,h3,h4⟩ := hsz
  constructor
  · have eq := spectrum P h S ![false,true,true,true,true] hs (by decide)
    norm_num [Fin.sum_univ_succ, sg, wt, h0,h1,h2,h3,h4] at eq
    omega
  intro a ha u
  have hsa : (S a).card = 4 := by fin_cases a <;> simp_all
  have ht : ∑ i, (S i).card = 16 := by norm_num [Fin.sum_univ_succ,h0,h1,h2,h3,h4]
  constructor
  · intro hu
    have eq := lineFour h S hs a u hu
    rw [ht,hsa] at eq
    unfold cnt at eq
    omega
  intro hu
  have hi (x : Grid) (hx : P a x = u) : cnt P S x = 0 ∨ cnt P S x = 2 := by
    have hle : cnt P S x ≤ ((univ.erase a).erase (0 : Fin 5)).card := by
      apply card_le_card
      intro i hi
      have hmem := (mem_filter.mp hi).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      · rintro rfl
        simp [card_eq_zero.mp h0] at hmem
      · rintro rfl
        exact hu (hx ▸ hmem)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hle
    obtain ⟨k,hk⟩ : Even (cnt P S x) := hs x
    omega
  have he0 (x : Grid) :
      (if P a x = u then 1 else 0) * cnt P S x =
        2 * (if P a x = u ∧ cnt P S x = 2 then 1 else 0) := by
    by_cases he : P a x = u
    · rcases hi x he with hh|hh <;> simp [hh,he]
    · simp [he]
  have he1 (x : Grid) :
      (if P a x = u then (1 : ℕ) else 0) =
        (if P a x = u ∧ cnt P S x = 0 then 1 else 0) +
        (if P a x = u ∧ cnt P S x = 2 then 1 else 0) := by
    by_cases he : P a x = u
    · rcases hi x he with hh|hh <;> simp [hh,he]
    · simp [he]
  have eq := lineSum h S a u
  simp_rw [he0] at eq
  rw [← Finset.mul_sum, ht,hsa] at eq
  have eq' := sum_congr (s₁ := univ) rfl (fun x _ => he1 x)
  rw [single h a (fun v => if v = u then (1 : ℕ) else 0),sum_add_distrib] at eq'
  simp only [sum_boole, Nat.cast_id, hu, ↓reduceIte] at eq
  rw [sum_boole, sum_boole, sum_boole] at eq'
  have uu : (univ.filter fun v : Letter => v = u) = {u} := by ext; simp
  rw [uu,card_singleton] at eq'
  simp only [Nat.cast_id, cnt] at eq eq'
  have aux (b c : ℕ) (hp : 10 * 1 = b + c) (hq : 2 * c + 4 = 16 + 0) :
      b = 4 ∧ c = 6 := by omega
  exact aux _ _ eq' eq

def countAt (S : Table) (i : Fin 5) (t : Bool) := if t then (S i).card else 10 - (S i).card

theorem forcePair {P : Net} (h : Five P) (S : Table) (i j : Fin 5) (hij : i ≠ j)
    (b : Fin 5 → Bool)
    (hc : PtTypeCnt P S b = countAt S i (b i) * countAt S j (b j)) :
    (univ.filter fun x => ∀ k, mark P S x k = b k) =
      (univ.filter fun x => mark P S x i = b i ∧ mark P S x j = b j) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 i, (mem_filter.mp hx).2 j⟩
  let f (k : Fin 5) (u : Letter) : ℕ := if decide (u ∈ S k) = b k then 1 else 0
  have hf (k : Fin 5) : ∑ u, f k u = countAt S k (b k) := by
    unfold f countAt
    cases b k
    · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte, sum_boole, Nat.cast_id]
      have hh := card_filter_add_card_filter_not (s := univ) (fun u => u ∈ S k)
      have eh : (univ.filter fun u => u ∈ S k) = S k := by ext; simp
      rw [eh,card_univ, Fintype.card_fin] at hh
      exact Nat.eq_sub_of_add_eq' hh
    · simp
  have he := pair h i j hij (f i) (f j)
  rw [hf,hf, ← hc] at he
  have hh (x : Grid) :
      f i (P i x) * f j (P j x) =
      if mark P S x i = b i ∧ mark P S x j = b j then 1 else 0 := by
    change (if mark P S x i = b i then 1 else 0) * (if mark P S x j = b j then 1 else 0) = _
    by_cases he : mark P S x i = b i <;> simp [he]
  simp_rw [hh] at he
  rw [sum_boole, Nat.cast_id] at he
  exact he.le

theorem block (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) :
    ((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (2, 2, 2, 4, 6) →
        let Q : Finset Grid := Finset.univ.filter (fun x : Grid => P 0 x ∈ S 0 ∧ P 1 x ∈ S 1)
        Q.card = 4 ∧
        (∀ x ∈ Q, P 2 x ∈ S 2 ∧ P 3 x ∈ S 3 ∧ P 4 x ∉ S 4) ∧
        (∀ x : Grid, P 3 x ∈ S 3 → P 4 x ∈ S 4 → P 0 x ∉ S 0 ∧ P 1 x ∉ S 1 ∧ P 2 x ∉ S 2) ∧
        (∀ x : Grid, P 3 x ∉ S 3 → P 4 x ∉ S 4 → P 0 x ∉ S 0 ∧ P 1 x ∉ S 1 ∧ P 2 x ∉ S 2) := by
  intro hsz
  simp only [Prod.mk.injEq] at hsz
  obtain ⟨h0,h1,h2,h3,h4⟩ := hsz
  have e₁ := spectrum P h S ![true,true,true,true,false] hs (by decide)
  have e₂ := spectrum P h S ![false,false,false,true,true] hs (by decide)
  have e₃ := spectrum P h S ![false,false,false,false,false] hs (by decide)
  norm_num [Fin.sum_univ_succ, sg, wt, h0,h1,h2,h3,h4] at e₁ e₂ e₃
  have q₁ := forcePair h S 0 1 (by decide) ![true,true,true,true,false]
    (by norm_num [countAt,h0,h1]; omega)
  have q₂ := forcePair h S 3 4 (by decide) ![false,false,false,true,true]
    (by norm_num [countAt,h3,h4]; omega)
  have q₃ := forcePair h S 3 4 (by decide) ![false,false,false,false,false]
    (by norm_num [countAt,h3,h4]; omega)
  dsimp only
  simp [mark] at q₁ q₂ q₃
  refine ⟨?_,?_,?_,?_⟩
  · rw [← q₁]
    change PtTypeCnt P S ![true,true,true,true,false] = 4
    omega
  · intro x hx
    rw [← q₁] at hx
    have he := (mem_filter.mp hx).2
    exact ⟨by simpa using he 2, by simpa using he 3, by simpa using he 4⟩
  · intro x hx hy
    have hz := (mem_filter.mp (q₂.symm ▸ mem_filter.mpr ⟨mem_univ x,hx,hy⟩ :
      x ∈ univ.filter fun x => ∀ k, decide (P k x ∈ S k) = ![false,false,false,true,true] k)).2
    exact ⟨by simpa using hz 0, by simpa using hz 1, by simpa using hz 2⟩
  · intro x hx hy
    have hz := (mem_filter.mp (q₃.symm ▸ mem_filter.mpr ⟨mem_univ x,hx,hy⟩ :
      x ∈ univ.filter fun x => ∀ k, decide (P k x ∈ S k) = ![false,false,false,false,false] k)).2
    exact ⟨by simpa using hz 0, by simpa using hz 1, by simpa using hz 2⟩

def miss (j : Fin 5) (i : Fin 5) := decide (i ≠ j)
def top : Fin 5 → Bool := ![true,true,false,false,false]

theorem fourOnly (P : Net) (S : Table) (hs : IsRel P S)
    (x : Grid) (h0 : P 0 x ∈ S 0) (h1 : P 1 x ∈ S 1)
    (hn : mark P S x ≠ top) : cnt P S x = 4 := by
  have haux : ∀ a b c d e : Bool,
      let v : Fin 5 → Bool := ![a,b,c,d,e]
      v 0 = true → v 1 = true → Even (univ.filter fun i => v i = true).card →
      ¬(∀ i, v i = top i) → (univ.filter fun i => v i = true).card = 4 := by decide +kernel
  have eh : (univ.filter fun i => mark P S x i = true).card = cnt P S x := by
    simp [cnt,mark]
  have hu (v : Fin 5 → Bool) : v 0 = true → v 1 = true →
      Even (univ.filter fun i => v i = true).card → v ≠ top →
      (univ.filter fun i => v i = true).card = 4 := by
    have E : v = ![v 0,v 1,v 2,v 3,v 4] := by funext i; fin_cases i <;> rfl
    rw [E]
    exact fun a b c d => haux _ _ _ _ _ a b c (fun e => d (funext e))
  rw [← eh]
  exact hu (mark P S x) (by simp [mark,h0]) (by simp [mark,h1]) (eh.symm ▸ (show Even (cnt P S x) from hs x)) hn

theorem missed (P : Net) (S : Table) (x : Grid) (hx : cnt P S x = 4) :
    ∃ j, mark P S x = miss j := by
  let s := univ.filter (fun i => P i x ∈ S i)
  have he : (univ \ s).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin, show s.card = 4 from hx]
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  refine ⟨j,?_⟩
  funext i
  have hi : i ∈ univ \ s ↔ i ∈ ({j} : Finset (Fin 5)) := by rw [hj]
  simp [s] at hi
  simp only [mark,miss,decide_eq_decide]
  tauto

theorem otherLetter (s : Finset Letter) (hs : s.card = 2) (a : Letter) (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a,b} := by
  obtain ⟨p,q,hpq,h⟩ := card_eq_two.mp hs
  rw [h] at ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨q,hpq,h⟩
  · exact ⟨p,hpq.symm,by rw [h,pair_comm]⟩

theorem extendLetters {n : ℕ} (f : Fin n → Letter) (hf : Function.Injective f)
    (g : Fin n → Letter) (hg : Function.Injective g) :
    ∃ ρ : Equiv.Perm Letter, ∀ i, ρ (f i) = g i := by
  suffices hh : ∀ s : Finset (Fin n), ∃ ρ : Equiv.Perm Letter, ∀ i ∈ s, ρ (f i) = g i by
    simpa using hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (f a)) (g a)), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|his
    · simp
    · have hn : i ≠ a := by rintro rfl; contradiction
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, he i his]
      · exact e.injective.ne (hf.ne hn)
      · rw [he i his]
        exact hg.ne hn

theorem axis (s : Finset Letter) (a b c : Letter) (hab : a ≠ b) (hs : s = {a,b}) (hc : c ∉ s) :
    ∃ ρ : Equiv.Perm Letter, ρ a = 0 ∧ ρ b = 1 ∧ ρ c = 2 ∧
      ∀ v, ρ v ∈ ({0,1} : Finset Letter) ↔ v ∈ s := by
  simp [hs] at hc
  have hi : Function.Injective (![a,b,c] : Fin 3 → Letter) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab,hab.symm,hc.1,hc.2,Ne.symm hc.1,Ne.symm hc.2]
  obtain ⟨ρ,hρ⟩ := extendLetters _ hi ![0,1,2] (by
    intro i j; fin_cases i <;> fin_cases j <;> decide)
  have ha : ρ a = 0 := hρ 0
  have hb : ρ b = 1 := hρ 1
  refine ⟨ρ,ha,hb,hρ 2,?_⟩
  intro v
  rw [← ha,← hb,hs]
  simp

def cell : Fin 5 → Grid := ![(2,0),(0,2),(0,1),(1,0),(1,1)]
theorem cellInj : Function.Injective cell := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem morePoint (P : Net) (S : Table) (h : Five P) (hs : IsRel P S)
    (ht : ∑ i, (S i).card = 16) (i : Fin 5) (hi : (S i).card = 2)
    (u : Letter) (hu : u ∈ S i) (x : Grid) :
    ∃ y : Grid, P i y = u ∧ cnt P S y = 4 ∧ y ≠ x := by
  let s := univ.filter (fun y => P i y = u ∧ cnt P S y = 4)
  have hh : 2 * s.card + 10 + (S i).card = 16 := (lineFour h S hs i u hu).trans ht
  have he : ¬ s.card ≤ 1 := by omega
  by_contra! hf
  apply he
  have hy (y : Grid) (hy : y ∈ s) : y = x :=
    hf y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2
  exact card_le_one.mpr fun z hz w hw => (hy z hz).trans (hy w hw).symm

def sizes (S : Table) : Prop :=
    (S 0).card = 2 ∧ (S 1).card = 2 ∧ (S 2).card = 4 ∧ (S 3).card = 4 ∧ (S 4).card = 4

theorem specCorner (P : Net) (S : Table) (h : Five P) (hs : IsRel P S)
    (sz : sizes S) :
    PtTypeCnt P S top = 1 ∧ ∀ i, PtTypeCnt P S (miss i) = 1 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := sz
  constructor
  · have he := spectrum P h S top hs (by decide)
    norm_num [Fin.sum_univ_succ, sg, wt, h0,h1,h2,h3,h4,top] at he
    unfold top
    omega
  intro i
  have he := spectrum P h S (miss i) hs (by fin_cases i <;> decide)
  fin_cases i <;> norm_num [Fin.sum_univ_succ, sg, wt, h0,h1,h2,h3,h4,miss] at he ⊢ <;> omega

theorem uniq (P : Net) (S : Table) (b : Fin 5 → Bool) (hc : PtTypeCnt P S b = 1)
    (x y : Grid) (hx : mark P S x = b) (hy : mark P S y = b) : x = y := by
  unfold PtTypeCnt at hc
  exact card_le_one_iff.mp hc.le (mem_filter.mpr ⟨mem_univ _, congrFun hx⟩)
    (mem_filter.mpr ⟨mem_univ _, congrFun hy⟩)

theorem corner (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) (sz : sizes S) :
    ∃ (e : Equiv.Perm Grid) (ρ τ : Equiv.Perm Letter),
      (∀ x, ρ (P 0 (e x)) = x.1 ∧ τ (P 1 (e x)) = x.2) ∧
      (∀ v, ρ v ∈ ({0,1} : Finset Letter) ↔ v ∈ S 0) ∧
      (∀ v, τ v ∈ ({0,1} : Finset Letter) ↔ v ∈ S 1) ∧
      mark P S (e (0,0)) = top ∧
      (∀ i, cnt P S (e (cell i)) = 4) := by
  have hu := (specCorner P S h hs sz).1
  obtain ⟨h0,h1,h2,h3,h4⟩ := sz
  have ht : ∑ i, (S i).card = 16 := by norm_num [Fin.sum_univ_succ,h0,h1,h2,h3,h4]
  have hle : 0 < PtTypeCnt P S top := by omega
  unfold PtTypeCnt at hle
  obtain ⟨A,hA⟩ := card_pos.mp hle
  have hma : mark P S A = top := funext (mem_filter.mp hA).2
  have ha : P 0 A ∈ S 0 := by simpa [mark,top] using congrFun hma 0
  have hb : P 1 A ∈ S 1 := by simpa [mark,top] using congrFun hma 1
  have ha2 : cnt P S A = 2 := by
    have eh : (univ.filter fun i => mark P S A i = true).card = cnt P S A := by simp [cnt,mark]
    rw [← eh,hma]
    decide
  obtain ⟨r,hr,er⟩ := otherLetter _ h0 _ ha
  obtain ⟨c,hc,ec⟩ := otherLetter _ h1 _ hb
  have hf := h 0 1 (by decide)
  obtain ⟨B,hB⟩ := hf.2 (P 0 A,c)
  obtain ⟨C,hC⟩ := hf.2 (r,P 1 A)
  obtain ⟨D,hD⟩ := hf.2 (r,c)
  simp only [Prod.mk.injEq] at hB hC hD
  have hh (x : Grid) (hx : P 0 x ∈ S 0) (hy : P 1 x ∈ S 1) (hz : A ≠ x) :
      cnt P S x = 4 :=
    fourOnly P S hs x hx hy (fun he => hz (uniq P S top hu A x hma he))
  have hB4 := hh B (by rw [hB.1]; exact ha) (by simp [hB.2,ec])
    (fun he => hc ((congrArg (P 1) he).trans hB.2))
  have hC4 := hh C (by simp [hC.1,er]) (by rw [hC.2]; exact hb)
    (fun he => hr ((congrArg (P 0) he).trans hC.1))
  have hD4 := hh D (by simp [hD.1,er]) (by simp [hD.2,ec])
    (fun he => hr ((congrArg (P 0) he).trans hD.1))
  obtain ⟨E,hE,hE4,hne⟩ := morePoint P S h hs ht 0 h0 _ ha B
  obtain ⟨F,hF,hF4,hnf⟩ := morePoint P S h hs ht 1 h1 _ hb C
  have he : P 1 E ∉ S 1 := by
    rw [ec,mem_insert,mem_singleton]
    rintro (he|he)
    · have eq : E = A := hf.1 (Prod.ext hE he)
      rw [eq,ha2] at hE4
      contradiction
    · exact hne (hf.1 (Prod.ext (hE.trans hB.1.symm) (he.trans hB.2.symm)))
  have hg : P 0 F ∉ S 0 := by
    rw [er,mem_insert,mem_singleton]
    rintro (he|he)
    · have eq : F = A := hf.1 (Prod.ext he hF)
      rw [eq,ha2] at hF4
      contradiction
    · exact hnf (hf.1 (Prod.ext (he.trans hC.1.symm) (hF.trans hC.2.symm)))
  obtain ⟨ρ,r0,r1,r2,rmem⟩ := axis _ _ _ _ hr er hg
  obtain ⟨τ,c0,c1,c2,cmem⟩ := axis _ _ _ _ hc ec he
  let g : Grid ≃ Grid := (Equiv.ofBijective _ hf).trans (Equiv.prodCongr ρ τ)
  have ge (x : Grid) : g x = (ρ (P 0 x),τ (P 1 x)) := rfl
  have hm (x : Grid) : ρ (P 0 (g.symm x)) = x.1 ∧ τ (P 1 (g.symm x)) = x.2 := by
    have ee := g.apply_symm_apply x
    rw [ge] at ee
    exact ⟨congrArg Prod.fst ee,congrArg Prod.snd ee⟩
  refine ⟨g.symm,ρ,τ,hm,rmem,cmem,?_,?_⟩
  · have ee : g.symm (0,0) = A := g.symm_apply_eq.mpr (by rw [ge,r0,c0])
    rwa [ee]
  intro i
  have h₀ : g.symm (cell 0) = F := g.symm_apply_eq.mpr (by rw [ge,r2,hF,c0]; rfl)
  have h₁ : g.symm (cell 1) = E := g.symm_apply_eq.mpr (by rw [ge,hE,r0,c2]; rfl)
  have h₂ : g.symm (cell 2) = B := g.symm_apply_eq.mpr (by rw [ge,hB.1,hB.2,r0,c1]; rfl)
  have h₃ : g.symm (cell 3) = C := g.symm_apply_eq.mpr (by rw [ge,hC.1,hC.2,r1,c0]; rfl)
  have h₄ : g.symm (cell 4) = D := g.symm_apply_eq.mpr (by rw [ge,hD.1,hD.2,r1,c1]; rfl)
  fin_cases i <;> norm_num [h₀,h₁,h₂,h₃,h₄,hB4,hC4,hD4,hE4,hF4]

theorem arrange (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) (sz : sizes S)
    (e : Equiv.Perm Grid) (ρ τ : Equiv.Perm Letter)
    (he : ∀ x, ρ (P 0 (e x)) = x.1 ∧ τ (P 1 (e x)) = x.2)
    (hr : ∀ v, ρ v ∈ ({0,1} : Finset Letter) ↔ v ∈ S 0)
    (hc : ∀ v, τ v ∈ ({0,1} : Finset Letter) ↔ v ∈ S 1)
    (h4 : ∀ i, cnt P S (e (cell i)) = 4) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ i j, P (σ i) (e (cell j)) ∈ S (σ i) ↔ i ≠ j := by
  choose f hf using fun i => missed P S (e (cell i)) (h4 i)
  have hin : Function.Injective f := by
    intro i j hij
    apply cellInj
    apply e.injective
    exact uniq P S _ ((specCorner P S h hs sz).2 (f i)) _ _ (hf i) (by rw [hf j,hij])
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)
  have mem (j k : Fin 5) : P k (e (cell j)) ∈ S k ↔ k ≠ σ j := by
    have heq := congrFun (hf j) k
    change P k (e (cell j)) ∈ S k ↔ k ≠ f j
    simpa only [mark,miss,decide_eq_decide] using heq
  refine ⟨σ,?_,?_,fun i j => (mem j (σ i)).trans (not_congr σ.injective.eq_iff)⟩
  · by_contra hh
    have hj := (hr _).mpr ((mem 0 0).mpr (Ne.symm hh))
    rw [(he _).1] at hj
    exact (by decide : (cell 0).1 ∉ ({0,1} : Finset Letter)) hj
  · by_contra hh
    have hj := (hc _).mpr ((mem 1 1).mpr (Ne.symm hh))
    rw [(he _).2] at hj
    exact (by decide : (cell 1).2 ∉ ({0,1} : Finset Letter)) hj

def pick : Fin 5 → Fin 4 → Fin 5 :=
  ![![1,2,3,4],![0,2,3,4],![3,4,1,0],![2,4,1,0],![2,3,1,0]]
def lbl : Fin 4 → Letter := ![0,1,2,3]

theorem relabel (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) (sz : sizes S)
    (e : Equiv.Perm Grid) (h4 : ∀ i, cnt P S (e (cell i)) = 4)
    (i j : Fin 5) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hm : ∀ k, P j (e (cell k)) ∈ S j ↔ i ≠ k) :
    ∃ π : Equiv.Perm Letter, (∀ v, π v ∈ S22444 i ↔ v ∈ S j) ∧
       ∀ k, π (P j (e (cell (pick i k)))) = lbl k := by
  obtain ⟨h0,h1,h2,h3,h44⟩ := sz
  have ht : ∑ t, (S t).card = 16 := by norm_num [Fin.sum_univ_succ,h0,h1,h2,h3,h44]
  have hj4 : (S j).card = 4 := by fin_cases j <;> first | contradiction | assumption
  let f (k : Fin 4) := P j (e (cell (pick i k)))
  have hp : ∀ (i : Fin 5) (k : Fin 4), i ≠ pick i k := by decide
  have hin : Function.Injective (pick i) := by
    intro x y
    exact (show ∀ (a : Fin 5) (b c : Fin 4), pick a b = pick a c → b = c by decide +kernel) i x y
  have hmem (k : Fin 4) : f k ∈ S j := (hm _).mpr (hp i k)
  have fi : Function.Injective f := by
    intro a b hab
    have hl := lineFour h S hs j (f a) (hmem a)
    rw [ht,hj4] at hl
    have hn : (univ.filter fun x => P j x = f a ∧ cnt P S x = 4).card ≤ 1 := by omega
    apply hin
    apply cellInj
    apply e.injective
    exact card_le_one_iff.mp hn (mem_filter.mpr ⟨mem_univ _,rfl,h4 _⟩)
      (mem_filter.mpr ⟨mem_univ _, hab.symm,h4 _⟩)
  obtain ⟨π,hπ⟩ := extendLetters f fi lbl (by intro a b; fin_cases a <;> fin_cases b <;> decide)
  refine ⟨π,?_,hπ⟩
  have hset : univ.image f = S j :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun k _ => hmem k))
      (by rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin,hj4])
  have him : S22444 i = univ.image lbl := by fin_cases i <;> first | decide | contradiction
  intro v
  rw [him, ← hset]
  simp only [mem_image, mem_univ, true_and, ← hπ, π.injective.eq_iff]

theorem normalize (P : Net) (S : Table) (h : Five P) (hs : IsRel P S) (sz : sizes S) :
    ∃ Q : Net, NormProfile22444 Q := by
  obtain ⟨e,ρ,τ,he,hr,hc,hA,h4⟩ := corner P S h hs sz
  obtain ⟨σ,z,o,hm⟩ := arrange P S h hs sz e ρ τ he hr hc h4
  have hge (i : Fin 5) (hi : 2 ≤ i) : 2 ≤ σ i := by
    have h0 : σ i ≠ 0 := by rw [← z]; exact σ.injective.ne (show i ≠ 0 by omega)
    have h1 : σ i ≠ 1 := by rw [← o]; exact σ.injective.ne (show i ≠ 1 by omega)
    omega
  have hp (i : Fin 5) : ∃ π : Equiv.Perm Letter, (∀ v, π v ∈ S22444 i ↔ v ∈ S (σ i)) ∧
      (i = 0 → π = ρ) ∧ (i = 1 → π = τ) ∧
      (2 ≤ i → ∀ k, π (P (σ i) (e (cell (pick i k)))) = lbl k) := by
    by_cases h0 : i = 0
    · subst i
      rw [z]
      exact ⟨ρ,hr,fun _ => rfl,by simp,by simp⟩
    by_cases h1 : i = 1
    · subst i
      rw [o]
      exact ⟨τ,hc,by simp,fun _ => rfl,by simp⟩
    have hi : 2 ≤ i := by omega
    obtain ⟨π,hπ,hπ'⟩ := relabel P S h hs sz e h4 i (σ i) hi (hge i hi) (hm i)
    exact ⟨π,hπ,by simp [h0],by simp [h1],fun _ => hπ'⟩
  choose π hπ hz ho hpick using hp
  let Q : Net := fun i x => π i (P (σ i) (e x))
  have hQ : Five Q := by
    intro i j hij
    exact (Equiv.prodCongr (π i) (π j)).bijective.comp
      (Function.Bijective.comp (h (σ i) (σ j) (σ.injective.ne hij)) e.bijective)
  have hor (x : Grid) : Q 0 x = x.1 ∧ Q 1 x = x.2 := by
    simp only [Q,z,o,hz 0 rfl,ho 1 rfl]
    exact he x
  have hrel : IsRel Q S22444 := by
    intro x
    apply (prodMark Q S22444 x).mp
    rw [Fintype.prod_equiv σ (fun i => sg (mark Q S22444 x i)) (fun i => sg (mark P S (e x) i))
      (by intro i; simp [mark,Q,hπ])]
    exact (prodMark P S (e x)).mpr (hs _)
  have huge (i : Fin 5) (hi : 2 ≤ i) (v : Letter) (hv : v ∉ S22444 i) : 4 ≤ v.val :=
    (show ∀ (j : Fin 5), 2 ≤ j → ∀ w : Letter, w ∉ S22444 j → 4 ≤ w.val by decide) i hi v hv
  have h00 (i : Fin 5) (hi : 2 ≤ i) : 4 ≤ (Q i (0,0)).val := by
    apply huge i hi
    unfold Q
    rw [hπ i]
    have hh : top (σ i) = false :=
      (show ∀ k : Fin 5, 2 ≤ k → top k = false by decide) _ (hge i hi)
    simpa [mark] using (congrFun hA (σ i)).trans hh
  have hdiag (i : Fin 5) (hi : 2 ≤ i) : 4 ≤ (Q i (cell i)).val := by
    apply huge i hi
    unfold Q
    rw [hπ i,hm]
    exact fun he => he rfl
  have hk (i : Fin 5) (hi : 2 ≤ i) (k : Fin 4) : Q i (cell (pick i k)) = lbl k := hpick i hi k
  refine ⟨Q,hQ,hor,hrel,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨h00 2 (by decide),h00 3 (by decide),h00 4 (by decide)⟩
  · exact ⟨hdiag 2 (by decide),hk 3 (by decide) 0,hk 4 (by decide) 0⟩
  · exact ⟨hk 2 (by decide) 0,hdiag 3 (by decide),hk 4 (by decide) 1⟩
  · exact ⟨hk 2 (by decide) 1,hk 3 (by decide) 1,hdiag 4 (by decide)⟩
  · exact ⟨hk 2 (by decide) 2,hk 3 (by decide) 2,hk 4 (by decide) 2⟩
  · exact ⟨hk 2 (by decide) 3,hk 3 (by decide) 3,hk 4 (by decide) 3⟩

end
end FiveCodes19

open FiveCodes19 in
theorem Conjectures.MolsTen.FiveNetWeightSixteenForcingAndNormalization : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let IsRel : Net → (Fin 5 → Finset Letter) → Prop :=
    fun P S => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card
  let PtTypeCnt : Net → (Fin 5 → Finset Letter) → (Fin 5 → Bool) → ℕ :=
    fun P S b =>
      (Finset.univ.filter (fun x : Grid => ∀ i : Fin 5, decide (P i x ∈ S i) = b i)).card
  let S22444 : Fin 5 → Finset Letter :=
    ![({0, 1} : Finset Letter), {0, 1}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}]
  let NormProfile22444 : Net → Prop := fun P =>
    Five P ∧
    (∀ x : Grid, P 0 x = x.1 ∧ P 1 x = x.2) ∧
    IsRel P S22444 ∧
    (4 ≤ (P 2 (0, 0)).val ∧ 4 ≤ (P 3 (0, 0)).val ∧ 4 ≤ (P 4 (0, 0)).val) ∧
    (4 ≤ (P 2 (0, 1)).val ∧ P 3 (0, 1) = 0 ∧ P 4 (0, 1) = 0) ∧
    (P 2 (1, 0) = 0 ∧ 4 ≤ (P 3 (1, 0)).val ∧ P 4 (1, 0) = 1) ∧
    (P 2 (1, 1) = 1 ∧ P 3 (1, 1) = 1 ∧ 4 ≤ (P 4 (1, 1)).val) ∧
    (P 2 (0, 2) = 2 ∧ P 3 (0, 2) = 2 ∧ P 4 (0, 2) = 2) ∧
    (P 2 (2, 0) = 3 ∧ P 3 (2, 0) = 3 ∧ P 4 (2, 0) = 3)
  exact
    ∀ (P : Net) (S : Fin 5 → Finset Letter), Five P → IsRel P S →
      ((((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (0, 4, 4, 4, 4) →
        PtTypeCnt P S ![false, true, true, true, true] = 4 ∧
        ∀ (a : Fin 5), a ≠ 0 → ∀ u : Letter,
          (u ∈ S a →
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 4)).card = 1) ∧
          (u ∉ S a →
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 0)).card = 4 ∧
            (Finset.univ.filter (fun x : Grid =>
              P a x = u ∧
              (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card = 2)).card = 6)) ∧
       (((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (2, 2, 2, 4, 6) →
        let Q : Finset Grid := Finset.univ.filter (fun x : Grid => P 0 x ∈ S 0 ∧ P 1 x ∈ S 1)
        Q.card = 4 ∧
        (∀ x ∈ Q, P 2 x ∈ S 2 ∧ P 3 x ∈ S 3 ∧ P 4 x ∉ S 4) ∧
        (∀ x : Grid, P 3 x ∈ S 3 → P 4 x ∈ S 4 → P 0 x ∉ S 0 ∧ P 1 x ∉ S 1 ∧ P 2 x ∉ S 2) ∧
        (∀ x : Grid, P 3 x ∉ S 3 → P 4 x ∉ S 4 → P 0 x ∉ S 0 ∧ P 1 x ∉ S 1 ∧ P 2 x ∉ S 2)) ∧
       (((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (2, 2, 4, 4, 4) →
        ∃ P' : Net, NormProfile22444 P'))) := by
  dsimp only
  intro P S h hs
  refine ⟨quadrant P S h hs, block P S h hs, ?_⟩
  intro he
  simp only [Prod.mk.injEq] at he
  exact normalize P S h hs he
