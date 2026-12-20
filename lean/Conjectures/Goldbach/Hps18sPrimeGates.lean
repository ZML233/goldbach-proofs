import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
namespace PrimeGates
open Finset
abbrev SetN := Finset ℕ
abbrev Board := Finset (ℕ × ℕ)
abbrev Cap := ℕ → ℕ
variable (T X : SetN) (d c b : Cap) (E : Board)
def count (P : ℕ → Prop) [DecidablePred P] (i : ℕ) (J : SetN) :=
  (((X \ J).filter fun x => (i,x) ∈ E).filter P).card
def rank (i : ℕ) (J : SetN) :=
  min (d i) (count X E (fun x => ¬ Nat.Prime x) i J + min (b i) (count X E Nat.Prime i J))
def cost (J : SetN) := (∑ x ∈ J, c x) + ∑ i ∈ T, rank X d b E i J

def Good (f : SetN → ℕ) :=
  (∀ J K : SetN, J ⊆ K → f K ≤ f J) ∧
  ∀ J K, f (J ∪ K) + f (J ∩ K) ≤ f J + f K

lemma trunc {f : SetN → ℕ} (h : Good f) (n : ℕ) : Good (fun J => min n (f J)) := by
  constructor
  · exact fun J K s => min_le_min_left _ (h.1 J K s)
  intro J K
  have := h.2 J K
  have h₁ := h.1 J (J ∪ K) subset_union_left
  have h₂ := h.1 K (J ∪ K) subset_union_right
  dsimp
  omega

lemma counted (P : ℕ → Prop) [DecidablePred P] (i : ℕ) : Good (count X E P i) := by
  let F := fun J : SetN => ((X \ J).filter fun x => (i,x) ∈ E).filter P
  constructor
  · intro J K s
    exact card_le_card (filter_subset_filter _ (filter_subset_filter _ (fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (s h)⟩)))
  intro J K
  have u : F (J ∪ K) = F J ∩ F K := by ext; simp [F]; tauto
  have v : F (J ∩ K) = F J ∪ F K := by ext; simp [F]; tauto
  change (F _).card + (F _).card ≤ (F J).card + (F K).card
  rw [u,v,add_comm,card_union_add_card_inter]

lemma submod (J K : SetN) :
    cost T X d c b E (J ∪ K) + cost T X d c b E (J ∩ K) ≤
    cost T X d c b E J + cost T X d c b E K := by
  unfold cost
  rw [add_add_add_comm, add_add_add_comm (∑ x ∈ J, c x), sum_union_inter,
    ← sum_add_distrib, ← sum_add_distrib]
  apply Nat.add_le_add_left
  refine sum_le_sum fun i _ => ?_
  have h := counted X E (fun x => ¬ Nat.Prime x) i
  have g := trunc (counted X E Nat.Prime i) (b i)
  have plus {f r : SetN → ℕ} (a : Good f) (z : Good r) : Good (fun S => f S + r S) := by
    refine ⟨fun L M s => Nat.add_le_add (a.1 L M s) (z.1 L M s), fun L M => ?_⟩
    dsimp
    have := a.2 L M
    have := z.2 L M
    omega
  exact (trunc (plus h g) (d i)).2 J K

def dec (a : Cap) (j : ℕ) : Cap := fun k => if k = j then a k - 1 else a k
def gate (i x : ℕ) := if Nat.Prime x then dec b i else b
def valid (i x : ℕ) := (i,x) ∈ E ∧ 0 < d i ∧ (Nat.Prime x → 0 < b i)

variable {T X d c b E} {i x : ℕ}

lemma residual (hx : x ∈ X) (hv : valid d b E i x) (K : SetN) :
    rank X (dec d i) (gate b i x) (E.erase (i,x)) i K + 1 = rank X d b E i (K.erase x) := by
  have step (P : ℕ → Prop) [DecidablePred P] :
      count X E P i (K.erase x) = count X (E.erase (i,x)) P i K + if P x then 1 else 0 := by
    let S := (X \ K).filter fun y => (i,y) ∈ E.erase (i,x)
    have eq : ((X \ K.erase x).filter fun y => (i,y) ∈ E) = insert x S := by
      ext y
      by_cases h : y = x
      · simp [h,hx,hv.1]
      · simp [S,h]
    have no : x ∉ S := by simp [S]
    unfold count
    rw [eq,filter_insert]
    change (if P x then insert x (S.filter P) else S.filter P).card = (S.filter P).card + _
    split <;> simp_all only [card_insert_of_notMem (show x ∉ S.filter P from fun h => no (mem_filter.mp h).1),add_zero]
  obtain ⟨_,hd,hb⟩ := hv
  unfold rank
  rw [step,step Nat.Prime]
  by_cases p : Nat.Prime x
  · specialize hb p
    simp [gate,dec,p]
    omega
  · simp [gate,dec,p]
    omega

lemma cols (c : Cap) (K : SetN) (x : ℕ) :
    (∑ y ∈ K, dec c x y) + (if x ∈ K then min 1 (c x) else 0) = ∑ y ∈ K, c y := by
  by_cases h : x ∈ K
  · have e : (∑ y ∈ K.erase x, dec c x y) = ∑ y ∈ K.erase x, c y :=
      sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1
    rw [← sum_erase_add K _ h, ← sum_erase_add K c h,e]
    simp [h,dec]
    omega
  simp only [ite_eq_right h,add_zero]
  exact sum_congr rfl fun y hy => ite_eq_right (fun e : y = x => h (e ▸ hy))


lemma better (K : SetN) (gain : rank X d b E i K < rank X d b E i (K.erase x)) :
    valid d b E i x ∧ ∀ L : SetN, K ⊆ L → rank X d b E i L < rank X d b E i (L.erase x) := by
  have step (P : ℕ → Prop) [DecidablePred P] (L : SetN) (mem : x ∈ L) :
      count X E P i (L.erase x) = count X E P i L +
        if x ∈ X ∧ (i,x) ∈ E ∧ P x then 1 else 0 := by
    let S := ((X \ L).filter fun y => (i,y) ∈ E).filter P
    have eq : (((X \ L.erase x).filter fun y => (i,y) ∈ E).filter P) =
        if x ∈ X ∧ (i,x) ∈ E ∧ P x then insert x S else S := by
      ext y
      by_cases e : y = x
      · subst y; split <;> simp [S,mem] <;> tauto
      · split <;> simp [S,e]
    have no : x ∉ S := by simp [S,mem]
    unfold count
    rw [eq]
    split <;> simp [no,S]
  have mem : x ∈ K := by
    by_contra h
    rw [erase_eq_of_notMem h] at gain
    exact lt_irrefl _ gain
  unfold rank at *
  rw [step _ K mem,step Nat.Prime K mem] at gain
  by_cases hx : x ∈ X <;> by_cases he : (i,x) ∈ E <;> simp [hx,he] at gain
  refine ⟨⟨he,?_,?_⟩,?_⟩
  · omega
  · intro p; simp [p] at gain; omega
  intro L s
  rw [step _ L (s mem),step Nat.Prime L (s mem)]
  have a := (counted X E Nat.Prime i).1 K L s
  have z := (counted X E (fun y => ¬ Nat.Prime y) i).1 K L s
  by_cases p : Nat.Prime x <;> simp [hx,he,p] at gain ⊢ <;> omega

lemma changeCost (hi : i ∈ T) (hx : x ∈ X) (hc : 0 < c x) (hv : valid d b E i x) (K : SetN) :
    cost T X (dec d i) (dec c x) (gate b i x) (E.erase (i,x)) K + 1 +
      rank X d b E i K + (if x ∈ K then 1 else 0) =
    cost T X d c b E K + rank X d b E i (K.erase x) := by
  have e : (∑ j ∈ T.erase i, rank X (dec d i) (gate b i x) (E.erase (i,x)) j K) =
      ∑ j ∈ T.erase i, rank X d b E j K := by
    refine sum_congr rfl fun j hj => ?_
    have ne := (mem_erase.mp hj).1
    unfold rank count gate
    split <;> simp [dec,ne]
  have a := cols c K x
  rw [min_eq_left hc] at a
  have r := residual (K := K) hx hv
  unfold cost
  rw [← sum_erase_add T _ hi,← sum_erase_add T (fun j => rank X d b E j K) hi,e]
  omega

def Bound (T X : SetN) (d c b : Cap) (E : Board) (k : ℕ) :=
  ∀ K ⊆ X, k ≤ cost T X d c b E K

lemma chooseRow {k : ℕ} (H : Bound T X d c b E (k+1)) (hx : x ∈ X) (hc : 0 < c x)
    (tight : ∃ K ⊆ X, x ∈ K ∧ cost T X d c b E K = k+1) :
    ∃ i ∈ T, valid d b E i x ∧ Bound T X (dec d i) (dec c x) (gate b i x) (E.erase (i,x)) k := by
  let F := X.powerset.filter fun K => x ∈ K ∧ cost T X d c b E K = k+1
  have mem (K) : K ∈ F ↔ K ⊆ X ∧ x ∈ K ∧ cost T X d c b E K = k+1 := by simp [F]
  obtain ⟨K,s,u⟩ := tight
  obtain ⟨J,hJ,m⟩ := exists_min_image F card ⟨K,(mem K).mpr ⟨s,u⟩⟩
  obtain ⟨sub,hxJ,eq⟩ := (mem J).mp hJ
  have inc : (∑ i ∈ T, rank X d b E i J) < ∑ i ∈ T, rank X d b E i (J.erase x) := by
    have a := H _ (Subset.trans (erase_subset x J) sub)
    have e := sum_erase_add J c hxJ
    unfold cost at eq a
    omega
  obtain ⟨i,hi,g⟩ := exists_lt_of_sum_lt inc
  obtain ⟨v,rise⟩ := better J g
  refine ⟨i,hi,v,fun L hL => ?_⟩
  have form := changeCost hi hx hc v L
  have low := H L hL
  by_cases h : x ∈ L
  · rw [ite_eq_left h] at form
    by_cases a : cost T X d c b E L = k+1
    · have f := submod T X d c b E J L
      have l := H _ (union_subset sub hL)
      have z := H _ (Subset.trans inter_subset_left sub : J ∩ L ⊆ X)
      have w := m (J ∩ L) ((mem _).mpr ⟨Subset.trans inter_subset_left sub,mem_inter.mpr ⟨hxJ,h⟩,by omega⟩)
      have j : J ⊆ L := by
        have q := eq_of_subset_of_card_le (inter_subset_left : J ∩ L ⊆ J) w
        exact fun y hy => (mem_inter.mp (show y ∈ J ∩ L from q.symm ▸ hy)).2
      have := rise L j
      omega
    have mon : rank X d b E i L ≤ rank X d b E i (L.erase x) :=
      le_of_not_gt fun gt => by
        have a := (counted X E Nat.Prime i).1 _ _ (erase_subset x L)
        have z := (counted X E (fun y => ¬ Nat.Prime y) i).1 _ _ (erase_subset x L)
        unfold rank at gt
        omega
    omega
  rw [ite_eq_right h,erase_eq_of_notMem h] at form
  omega

def Fits (T X : SetN) (d c b : Cap) (A : Board) :=
  (∀ i ∈ T, (A.filter (fun p => p.1 = i)).card ≤ d i ∧
    (A.filter (fun p => p.1 = i ∧ Nat.Prime p.2)).card ≤ b i) ∧
  ∀ x ∈ X, (A.filter (fun p => p.2 = x)).card ≤ c x

lemma unpack {A : Board} (hi : i ∈ T) (hx : x ∈ X) (no : (i,x) ∉ A) :
    Fits T X d c b (insert (i,x) A) ↔ 0 < c x ∧ 0 < d i ∧ (Nat.Prime x → 0 < b i) ∧
      Fits T X (dec d i) (dec c x) (gate b i x) A := by
  have cnt (P : ℕ × ℕ → Prop) [DecidablePred P] :
      ((insert (i,x) A).filter P).card = (A.filter P).card + if P (i,x) then 1 else 0 := by
    rw [filter_insert]
    split <;> simp [no]
  unfold Fits
  simp only [cnt]
  constructor
  · rintro ⟨row,col⟩
    have a := row i hi
    have z := col x hx
    simp only [true_and,ite_true] at a z
    have pos : Nat.Prime x → 0 < b i := by intro p; simp [p] at a; omega
    refine ⟨by omega,by omega,pos,fun j _hj => ?_,fun y _hy => ?_⟩
    · have h := row j _hj
      by_cases e : i = j
      · subst j
        by_cases p : Nat.Prime x <;> simp [p,dec,gate] at h ⊢ <;> omega
      · by_cases prime : Nat.Prime x <;> simpa [e,Ne.symm e,dec,gate,prime] using h
    · have h := col y _hy
      by_cases e : x = y
      · subst y; simp [dec] at h ⊢; omega
      · simpa [e,Ne.symm e,dec] using h
  rintro ⟨hc,hd,hb,row,col⟩
  constructor
  · intro j hj
    have h := row j hj
    by_cases e : i = j
    · subst j
      by_cases p : Nat.Prime x
      · specialize hb p; simp [p,dec,gate] at h ⊢; omega
      · simp [p,dec,gate] at h ⊢; omega
    · by_cases prime : Nat.Prime x <;> simpa [e,Ne.symm e,dec,gate,prime] using h
  intro y hy
  have h := col y hy
  by_cases e : x = y
  · subst y; simp [dec] at h ⊢; omega
  · simpa [e,Ne.symm e,dec] using h

lemma realize {d c b : Cap} {E : Board} {target : ℕ} (bound : Bound T X d c b E target) :
    ∃ table ⊆ E, Fits T X d c b table ∧ table.card = target := by
  by_cases zero : target = 0
  · exact ⟨∅,empty_subset _,by simp [Fits],by simp [zero]⟩
  obtain ⟨size,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have total := bound X (Subset.refl _)
  simp [cost,rank,count] at total
  obtain ⟨col,member,pos⟩ : ∃ col ∈ X, 0 < c col := by
    by_contra! neg
    rw [sum_eq_zero (fun col mem => Nat.eq_zero_of_le_zero (neg col mem))] at total
    omega
  have less : (∑ colId ∈ X, dec c col colId) < ∑ colId ∈ X, c colId := by
    have decrease := cols c X col
    rw [ite_eq_left member,min_eq_left pos] at decrease
    omega
  by_cases tight : ∃ cut ⊆ X, col ∈ cut ∧ cost T X d c b E cut = size+1
  · obtain ⟨row,inside,good,next⟩ := chooseRow bound member pos tight
    obtain ⟨table,sub,fit,num⟩ := realize next
    have no : (row,col) ∉ table := fun mem => (mem_erase.mp (sub mem)).1 rfl
    exact ⟨insert (row,col) table,insert_subset good.1 (Subset.trans sub (erase_subset _ _)),
      (unpack inside member no).mpr ⟨pos,good.2.1,good.2.2,fit⟩,by rw [card_insert_of_notMem no,num]⟩
  have next : Bound T X d (dec c col) b E (size+1) := by
    intro cut sub
    have low := bound cut sub
    have decrease := cols c cut col
    by_cases mem : col ∈ cut
    · have ne : cost T X d c b E cut ≠ size+1 := fun eq => tight ⟨cut,sub,mem,eq⟩
      rw [ite_eq_left mem,min_eq_left pos] at decrease
      unfold cost at *
      omega
    rw [ite_eq_right mem] at decrease
    unfold cost at low ⊢
    omega
  obtain ⟨table,sub,fit,num⟩ := realize next
  refine ⟨table,sub,⟨fit.1,fun idx mem => (fit.2 idx mem).trans ?_⟩,num⟩
  unfold dec
  split <;> omega
termination_by ∑ idx ∈ X, c idx
decreasing_by all_goals exact less

lemma upper {table : Board} (allowed : E ⊆ T ×ˢ X) (sub : table ⊆ E)
    (fit : Fits T X d c b table) (cut : SetN) :
    table.card ≤ cost T X d c b E cut := by
  induction table using Finset.induction_on generalizing E d c b with
  | empty => simp
  | @insert pair rest fresh prev =>
    obtain ⟨row,col⟩ := pair
    obtain ⟨edge,inc⟩ := insert_subset_iff.mp sub
    obtain ⟨inside,member⟩ := mem_product.mp (allowed edge)
    dsimp only at inside member
    obtain ⟨pos,rd,prime,smaller⟩ := (unpack inside member fresh).mp fit
    have validEdge : valid d b E row col := ⟨edge,rd,prime⟩
    have restrict : rest ⊆ E.erase (row,col) :=
      fun cell mem => mem_erase.mpr ⟨fun eq => fresh (eq ▸ mem),inc mem⟩
    have bound := prev (Subset.trans (erase_subset _ _) allowed) restrict smaller
    have form := changeCost inside member pos validEdge cut
    rw [card_insert_of_notMem fresh]
    by_cases present : col ∈ cut
    · rw [ite_eq_left present] at form
      have res := residual (K := cut) member validEdge
      have mono (pred : ℕ → Prop) [DecidablePred pred] :
          count X (E.erase (row,col)) pred row cut ≤ count X E pred row cut :=
        card_le_card (filter_subset_filter _ (fun val mem => mem_filter.mpr ⟨(mem_filter.mp mem).1,(mem_erase.mp (mem_filter.mp mem).2).2⟩))
      have ordinary := mono (fun val => ¬ Nat.Prime val)
      have primes := mono Nat.Prime
      have step : rank X (dec d row) (gate b row col) (E.erase (row,col)) row cut ≤ rank X d b E row cut := by
        unfold rank gate
        split <;> simp [dec] <;> omega
      omega
    rw [ite_eq_right present,erase_eq_of_notMem present] at form
    omega

end PrimeGates
open PrimeGates Finset


theorem Conjectures.Goldbach.Hps18sPrimeGates : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (d c b : ℕ → ℕ) (E : Finset (ℕ × ℕ)), E ⊆ T ×ˢ X →
      let ok := fun A : Finset (ℕ × ℕ) =>
        (∀ i ∈ T, (A.filter (fun p => p.1 = i)).card ≤ d i ∧
          (A.filter (fun p => p.1 = i ∧ Nat.Prime p.2)).card ≤ b i) ∧
        ∀ x ∈ X, (A.filter (fun p => p.2 = x)).card ≤ c x
      let U := fun (i : ℕ) (J : Finset ℕ) => (X \ J).filter (fun x => (i,x) ∈ E)
      let C := fun J : Finset ℕ => (∑ x ∈ J, c x) + ∑ i ∈ T, min (d i)
        (((U i J).filter (fun x => ¬ Nat.Prime x)).card + min (b i) ((U i J).filter Nat.Prime).card)
      ∃ A ⊆ E, ok A ∧ ∃ J ⊆ X, A.card = C J ∧
        (∀ B ⊆ E, ok B → B.card ≤ A.card) ∧ ∀ K ⊆ X, C J ≤ C K) := by
  classical
  intro rows cols demands limits quotas cells allowed
  let price := cost rows cols demands limits quotas cells
  obtain ⟨cut,mem,least⟩ := exists_min_image cols.powerset price ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have bound : Bound rows cols demands limits quotas cells (price cut) :=
    fun other sub => least other (mem_powerset.mpr sub)
  obtain ⟨table,sub,fit,num⟩ := realize bound
  exact ⟨table,sub,fit,cut,mem_powerset.mp mem,num,
    fun other inc feasible => (upper allowed inc feasible cut).trans num.ge, bound⟩
