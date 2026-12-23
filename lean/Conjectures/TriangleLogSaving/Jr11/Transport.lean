import Mathlib
import Conjectures.TriangleLogSaving.By13

/- SPDX-License-Identifier: Apache-2.0
The prime enumeration and the Euler criterion argument are adapted from
Conjectures.TriangleLogSaving.Jx10 in goldbach-proofs,
SHA256 6573ce10fb7624902c5b37b5da3af3ea9959b2b6de88dc1596cdbfb223d488ad.
Here we use the increasing order of the primes in the domain and prove
a transport result for arbitrary certified families of 175 rows. -/

noncomputable section
open Finset PhaseRows
namespace JR11Code

def D := range 171
def packed : ℕ := 7113702433438421441610225124709729695644019590669198593779923325389985003105030605303015374667817637647192213000683190204346774109661173306037784405413480153810598527224798299771951986699879337541220047309039942596567262224122191617483840883102168878084425789304507518770404846020411042891984987259698327078222105737824247944661402679561751320498887504950051985166920549898986358992728878879121656952433214793396886318997859374438697263105451546400535520528870260437855698811051550132036067712410283456462313681601768602079581372698410097571640069038120729180012096171447399998244469346735953867151546599432622386415079336135660567599225735970759183624181181704816075336546249356883456104260332056640008574265242265076264516286330584626845226485994685042527928757845795085
def q (x : ℕ) := (packed >>> (15*x)) % 32768

lemma valid : Cert := ⟨validCells, validSmall, validCount, validDiff, validCover, validRank,
  validMasks, validAB, validBC, validCA⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma pOk : ∀ x ∈ D, 8407 < q x ∧ q x < 16812 ∧ (q x) % 2 = 1 ∧
    Nat.minFac (q x) = q x ∧ Nat.minFac (16814-q x) = 16814-q x := by decide +kernel

lemma points (x : ℕ) (hx : x ∈ D) : 1013 < q x ∧ q x ∈ rowset := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pOk x hx
  refine ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
    Nat.prime_def_minFac.mpr ⟨by omega,h₄⟩, Nat.odd_iff.mpr h₃,
    Nat.prime_def_minFac.mpr ⟨by omega,h₅⟩,Nat.odd_iff.mpr (by omega)⟩⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
lemma onto : table.all (fun r => decide (r.q ∈ D.image q)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
lemma distinct : Set.InjOn q (↑D : Set ℕ) := by
  change ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → q x = q y → x = y
  decide +kernel


lemma imageQ : D.image q = rowset := by
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (points x hx).2
  · intro h
    obtain ⟨r,hr,rfl⟩ := cover valid h
    exact of_decide_eq_true (List.all_eq_true.mp onto _ hr)

def observe (sw p : ℕ) (l : List (ℕ × ℕ)) :=
  l.foldr (fun m s => pick p m ^^^ s) sw

def Correct (cols : List (ℕ × ℕ)) : Prop :=
  cols.all (fun m => 2 ≤ m.1 && m.1 < 1013 && Nat.minFac m.1 == m.1) = true ∧
    (cols.map Prod.fst).Pairwise (· ≠ ·)

instance (cols : List (ℕ × ℕ)) : Decidable (Correct cols) := by
  unfold Correct
  infer_instance

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma sizePrime : ((List.range 1013).filter (fun p => 2 ≤ p && sieve p)).length = 169 := by
  decide +kernel

variable {cols : List (ℕ × ℕ)}

lemma primeInfo (columns : Correct cols) (m) (hm : m ∈ cols) : m.1.Prime ∧ m.1 < 1013 := by
  have h := List.all_eq_true.mp columns.1 _ hm
  simp at h
  exact ⟨Nat.prime_def_minFac.mpr ⟨h.1.1,h.2⟩,h.1.2⟩

lemma indexBound : Nat.count Nat.Prime 1013 ≤ 169 := by
  rw [←sizePrime,Nat.count_eq_card_filter_range]
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro p hp
  obtain ⟨ha,h⟩ := mem_filter.mp hp
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp ha),by simp [sift h,h.two_le]⟩)

lemma allowed (columns : Correct cols) (j : ℕ) : mask j cols ⊆ range 169 := by
  intro i hi
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have h := primeInfo columns m (List.mem_filter.mp hm).1
  exact mem_range.mpr ((Nat.count_strict_mono h.1 h.2).trans_le indexBound)

lemma evenTest (columns : Correct cols) (sw q j : ℕ) (hp : q.Prime) (hq : 1013 < q)
    (l : List (ℕ × ℕ)) (hl : ∀ m ∈ l, m ∈ cols)
    (hn : l.Pairwise (fun a b => a.1 ≠ b.1)) :
    Even (∑ i ∈ mask j l, bit q i) ↔ (observe sw q l).testBit j = sw.testBit j := by
  induction l with
  | nil => simp [mask,observe]
  | cons m l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hn
    have hm := primeInfo columns m (hl m (by simp))
    have hl' (t) (ht : t ∈ l) := hl t (List.mem_cons_of_mem _ ht)
    have hnot : Nat.count Nat.Prime m.1 ∉ mask j l := by
      intro he
      obtain ⟨t,ht,ht'⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have hh := (List.mem_filter.mp ht).1
      exact h₁ _ hh (by rw [←Nat.nth_count hm.1,←Nat.nth_count (primeInfo columns t (hl' t hh)).1,ht'])
    have he := power_criterion hm.1 (hm.2.trans hq) hp
    have hi := ih hl' h₂
    have hobserve : observe sw q (m::l) = pick q m ^^^ observe sw q l := rfl
    rw [hobserve,Nat.testBit_xor]
    cases hbit : m.2.testBit j
    · have heq : mask j (m::l) = mask j l := by simp [mask,hbit]
      rw [heq,hi]
      unfold pick
      split <;> simp [hbit]
    · have heq : mask j (m::l) = insert (Nat.count Nat.Prime m.1) (mask j l) := by
        simp [mask,hbit]
      rw [heq,sum_insert hnot,Nat.even_add,hi,bit,Nat.nth_count hm.1]
      unfold pick
      by_cases h : m.1^(q/2) % q=1
      · simp [he,h]
      · simp [he,h,hbit]
        cases (observe sw q l).testBit j <;> cases sw.testBit j <;> decide

def cut (s : Finset ℕ) := rowset.filter fun p => Odd (∑ k ∈ s, bit p k)

def Coded (R : ℕ → Finset ℕ) (sw : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ D, ∀ j ∈ range 175, (observe sw (q x) L).testBit j = true ↔ x ∈ R j

variable {R : ℕ → Finset ℕ} {sw : ℕ}

lemma faithful (hc : Correct cols) (ht : Coded R sw cols) (j : ℕ) (hj : j < 175)
    (x : ℕ) (hx : x ∈ D) :
    q x ∈ cut (mask j cols) ↔ if sw.testBit j then x ∉ R j else x ∈ R j := by
  obtain ⟨hl,hq⟩ := points _ hx
  have he := evenTest hc sw (q x) j (mem_filter.mp hq).2.2.1 hl cols
    (fun _ h => h) (List.pairwise_map.mp hc.2)
  unfold cut
  rw [mem_filter,and_iff_right hq,← Nat.not_even_iff_odd,he,
    ← ht x hx j (mem_range.mpr hj)]
  cases sw.testBit j <;> cases (observe sw (q x) cols).testBit j <;> decide

lemma different (hc : Correct cols) (ht : Coded R sw cols)
    (sub : ∀ i, R i ⊆ D) (smallRow : ∀ j, j < 175 → (R j).card ≤ 60)
    (hinj : Set.InjOn R (↑(range 175) : Set ℕ)) :
    Set.InjOn (fun j => mask j cols) (↑(range 175) : Set ℕ) := by
  intro i hi j hj he
  change mask i cols = mask j cols at he
  have hh (x : ℕ) (hx : x ∈ D) :=
    (faithful hc ht i (mem_range.mp hi) x hx).symm.trans
      ((show q x ∈ cut (mask i cols) ↔ q x ∈ cut (mask j cols) by rw [he]).trans (faithful hc ht j (mem_range.mp hj) x hx))
  have miss : ¬ D ⊆ R i ∪ R j := by
    intro inc
    have le := (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add (smallRow i (mem_range.mp hi)) (smallRow j (mem_range.mp hj))))
    rw [D,card_range] at le
    omega
  obtain ⟨x,hx,hout⟩ := not_subset.mp miss
  rw [mem_union,not_or] at hout
  have same : sw.testBit i = sw.testBit j := by
    have := hh x hx
    simpa [hout.1,hout.2] using this
  apply hinj hi hj
  ext y
  by_cases hy : y ∈ D
  · have ho := hh y hy
    rw [same] at ho
    cases h : sw.testBit j
    · simpa [h] using ho
    · exact not_iff_not.mp (by simpa [h] using ho)
  exact iff_of_false (fun t => hy (sub _ t)) (fun t => hy (sub _ t))

def good (A : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ A, 0 ≤ w x) ∧ 3 ≤ (A.filter fun x => 0 < w x).card

lemma transferred (w : ℕ → ℝ) (h : good rowset w) : good D (w ∘ q) := by
  refine ⟨fun x hx => h.1 _ (points x hx).2, ?_⟩
  refine h.2.trans ((card_le_card ?_).trans (card_image_le (f:=q)))
  intro p hp
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  rw [←imageQ] at hp
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx',hx⟩,rfl⟩

def sq (s : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ p ∈ rowset, if p ∈ cut s then -w p else w p)^2

def reading (S : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ S then -w x else w x)^2

lemma reads (hc : Correct cols) (ht : Coded R sw cols) (j : ℕ) (hj : j < 175)
    (w : ℕ → ℝ) : sq (mask j cols) w = reading (R j) (w ∘ q) := by
  unfold sq reading
  rw [←imageQ,sum_image distinct,sq_eq_sq_iff_eq_or_eq_neg]
  cases h : sw.testBit j
  · left
    refine sum_congr rfl ?_
    intro x hx
    simp only [faithful hc ht j hj x hx,h,Bool.false_eq_true,↓reduceIte,Function.comp_apply]
  · right
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro x hx
    simp only [faithful hc ht j hj x hx,h,↓reduceIte,Function.comp_apply]
    by_cases hm : x ∈ R j <;> simp [hm]

lemma via_embedding (I : Finset ℕ) (hI : I.card = 175) (S : Finset ℕ) (f : ℕ → ℕ)
    (V : ℕ → Finset ℕ) (g : Finset ℕ → (ℕ → ℝ) → ℝ)
    (hf : D.image f = S)
    (fit : ∀ i, V i ⊆ range 169)
    (inj : Set.InjOn V (↑I : Set ℕ))
    (pull : ∀ w, good S w → good D (w ∘ f))
    (sim : ∀ j ∈ I, ∀ w, g (V j) w = reading (R j) (w ∘ f))
    (recover : ∀ e ∈ I, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∀ i ∈ I, i ≠ e → reading (R i) w = reading (R i) v) →
      ∀ x ∈ D, w x = v x) :
    ∃ H : Finset (Finset ℕ), H ⊆ (range 169).powerset ∧ H.card = 175 ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good S w → good S v →
      (∀ U ∈ H.erase E, g U w = g U v) → ∀ i ∈ S, w i = v i := by
  refine ⟨I.image V, image_subset_iff.mpr (fun j _ => mem_powerset.mpr (fit j)), ?_, ?_⟩
  · rw [card_image_of_injOn inj, hI]
  intro E hE w v hw hv h i him
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have same (j) (hj : j ∈ I) (hne : j ≠ e) :
      reading (R j) (w ∘ f) = reading (R j) (v ∘ f) := by
    rw [← sim j hj, ← sim j hj]
    have hne' : V j ≠ V e := fun t => hne (inj hj he t)
    exact h (V j) (mem_erase.mpr ⟨hne', mem_image_of_mem V hj⟩)
  have step := recover e he (w ∘ f) (v ∘ f) (pull w hw) (pull v hv) same
  rw [← hf] at him
  obtain ⟨x,hx,rfl⟩ := mem_image.mp him
  exact step x hx

theorem transport (hc : Correct cols) (ht : Coded R sw cols)
    (sub : ∀ i, R i ⊆ D) (sm : ∀ j, j < 175 → (R j).card ≤ 60)
    (hinj : Set.InjOn R (↑(range 175) : Set ℕ))
    (recover : ∀ e ∈ range 175, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∀ i ∈ range 175, i ≠ e → reading (R i) w = reading (R i) v) →
      ∀ x ∈ D, w x = v x) :
    ∃ H : Finset (Finset ℕ), H ⊆ (range 169).powerset ∧ H.card = 175 ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good rowset w → good rowset v →
      (∀ U ∈ H.erase E, sq U w = sq U v) → ∀ i ∈ rowset, w i = v i := by
  exact via_embedding (R := R) (range 175) (card_range _) rowset q (fun j => mask j cols) sq imageQ (allowed hc)
    (different hc ht sub sm hinj) transferred (fun j hj => reads hc ht j (mem_range.mp hj)) recover

end JR11Code
end
