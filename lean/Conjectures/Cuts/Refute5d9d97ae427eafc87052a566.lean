import Mathlib
import Conjectures.TriangleLogSaving.Jy04

/- JY05. The incidence data, regrouping, separation argument and balance
   construction are from Jy04Aux. Count pair demands separately, then
   double the score of every triple split by precisely two new rows. -/
namespace JY05Count
open Jy04Aux Finset

def hit (u : ℕ) := if u = 0 then 0 else 1
def iso (u : ℕ) := if u = 2 then 1 else 0
def both (u v : ℕ) := hit u * hit v
def units (u v : ℕ) := both u v * (iso u + iso v)
def live (u v w : ℕ) := hit (u + v + w)

-- The score is shifted by six per incidence.
def pts (k m : ℕ) := if k = 2 then 2 + 6*m else 6 + 3*m - k

lemma rowFacts : ∀ u ∈ range 3, ∀ v ∈ range 3, ∀ w ∈ range 3, u = 0 ∨ v = 0 ∨ w = 0 →
    hit u + hit v + hit w ≤ 2 * live u v w ∧
    both u v + both u w + both v w ≤ live u v w ∧
    units u v + units u w + units v w ≤ iso u + iso v + iso w ∧
    hit u + both v w ≤ live u v w ∧
    hit v + both u w ≤ live u v w ∧
    hit w + both u v ≤ live u v w ∧
    2*(u*v) ≤ 2*both u v + 3*units u v ∧
    2*(u*w) ≤ 2*both u w + 3*units u w ∧
    2*(v*w) ≤ 2*both v w + 3*units v w ∧
    u*v + u*w ≤ 2*hit u + 2*iso u ∧
    u*v + v*w ≤ 2*hit v + 2*iso v ∧
    u*w + v*w ≤ 2*hit w + 2*iso w ∧
    iso u ≤ hit u ∧ iso v ≤ hit v ∧ iso w ≤ hit w := by
  decide +kernel

lemma pts_min (k m : ℕ) (hm : m ≤ k) (ha : 8 ≤ 2*k + 2*m) :
    2 ≤ k ∧ k + pts k m ≥ 6 + 3*m ∧ (k = 2 → k + pts k m ≥ 10 + 3*m) := by
  unfold pts
  split_ifs <;> omega

lemma pair_min (d p : ℕ) (h : 8 ≤ 2*d + 3*p) :
    (d ≤ 3 → 5 ≤ d + 2*p) ∧ (d ≤ 2 → 2 ≤ p) := by
  omega

set_option maxHeartbeats 2000000 in
lemma arithmetic (k l r m s t d e f p q z n : ℕ)
    (hn : n ≤ 6) (hk : k + l + r ≤ 2*n)
    (hd : d + e + f ≤ n) (hp : p + q + z ≤ m + s + t)
    (ha : k + f ≤ n) (hb : l + e ≤ n) (hc : r + d ≤ n)
    (hdp : 8 ≤ 2*d + 3*p) (heq : 8 ≤ 2*e + 3*q) (hfz : 8 ≤ 2*f + 3*z)
    (hkm : 8 ≤ 2*k + 2*m) (hls : 8 ≤ 2*l + 2*s) (hrt : 8 ≤ 2*r + 2*t)
    (hm : m ≤ k) (hs : s ≤ l) (ht : t ≤ r) :
    21 ≤ pts k m + pts l s + pts r t ∧
    (n ≤ 5 → 26 ≤ pts k m + pts l s + pts r t) := by
  obtain ⟨k2, bk, ek⟩ := pts_min k m hm hkm
  obtain ⟨l2, bl, el⟩ := pts_min l s hs hls
  obtain ⟨r2, br, er⟩ := pts_min r t ht hrt
  have min4 : 4 ≤ m + s + t := by omega
  have min5 : n ≤ 5 → 5 ≤ m + s + t := by omega
  by_cases h : k = 2 ∨ l = 2 ∨ r = 2
  · have bonus : 22 + 3*(m+s+t) ≤
        k + l + r + (pts k m + pts l s + pts r t) := by
      rcases h with h | h | h
      · have := ek h
        omega
      · have := el h
        omega
      · have := er h
        omega
    omega
  have a : 3 ≤ k := by omega
  have b : 3 ≤ l := by omega
  have c3 : 3 ≤ r := by omega
  obtain ⟨d3,d2⟩ := pair_min d p hdp
  obtain ⟨e3,e2'⟩ := pair_min e q heq
  obtain ⟨f3,f2⟩ := pair_min f z hfz
  have dp := d3 (by omega)
  have eq' := e3 (by omega)
  have fz := f3 (by omega)
  constructor
  · omega
  · intro nn
    have po := d2 (by omega)
    have qo := e2' (by omega)
    have zo := f2 (by omega)
    omega

def scores (X : Finset (Finset ℕ)) (u : Finset ℕ → ℕ) :=
  pts (∑ E ∈ X, hit (u E)) (∑ E ∈ X, iso (u E))

set_option maxHeartbeats 4000000 in
lemma localScore (X : Finset (Finset ℕ)) (u v w : Finset ℕ → ℕ)
    (hr : ∀ E ∈ X, u E ≤ 2 ∧ v E ≤ 2 ∧ w E ≤ 2 ∧
      (u E = 0 ∨ v E = 0 ∨ w E = 0))
    (h01 : 4 ≤ ∑ E ∈ X, u E * v E) (h02 : 4 ≤ ∑ E ∈ X, u E * w E)
    (h12 : 4 ≤ ∑ E ∈ X, v E * w E)
    (hn : (∑ E ∈ X, live (u E) (v E) (w E)) ≤ 6) :
    21 ≤ scores X u + scores X v + scores X w ∧
    ((∑ E ∈ X, live (u E) (v E) (w E)) ≤ 5 →
      26 ≤ scores X u + scores X v + scores X w) := by
  have hrow := fun E (hE : E ∈ X) =>
    rowFacts (u E) (mem_range.mpr (Nat.lt_succ_of_le (hr E hE).1))
      (v E) (mem_range.mpr (Nat.lt_succ_of_le (hr E hE).2.1))
      (w E) (mem_range.mpr (Nat.lt_succ_of_le (hr E hE).2.2.1)) (hr E hE).2.2.2
  have hk := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).1)
  have hd := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.1)
  have hp := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.2.1)
  have ha := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.2.2.1)
  have hb := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.2.2.2.1)
  have hc := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.2.2.2.2.1)
  have hdp := Finset.sum_le_sum (s := X) (fun E hE => (hrow E hE).2.2.2.2.2.2.1)
  have tailRows := fun E (hE : E ∈ X) => (hrow E hE).2.2.2.2.2.2.2
  have heq := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).1)
  have hfz := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.1)
  have hkm := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.1)
  have hls := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.2.1)
  have hrt := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.2.2.1)
  have hm := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.2.2.2.1)
  have hs := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.2.2.2.2.1)
  have ht := Finset.sum_le_sum (s := X) (fun E hE => (tailRows E hE).2.2.2.2.2.2.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hk hd hp ha hb hc hdp heq hfz hkm hls hrt
  unfold scores
  exact arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ hn hk hd hp ha hb hc
    ((Nat.mul_le_mul_left 2 h01).trans hdp) ((Nat.mul_le_mul_left 2 h02).trans heq)
    ((Nat.mul_le_mul_left 2 h12).trans hfz) ((Nat.add_le_add h01 h02).trans hkm)
    ((Nat.add_le_add h01 h12).trans hls) ((Nat.add_le_add h02 h12).trans hrt) hm hs ht

def fresh (H : Finset (Finset ℕ)) :=
  H.filter (fun U => U ∉ (range 173).image C)

def Separates (H : Finset (Finset ℕ)) : Prop :=
  ∀ x < 171, ∀ y < 171, ∀ z < 171, x ≠ y → x ≠ z → y ≠ z →
      ∃ U₁ ∈ H, ∃ U₂ ∈ H, U₁ ≠ U₂ ∧ ((x ∈ U₁ ↔ y ∉ U₁) ∧ (x ∈ U₁ ↔ z ∉ U₁)) ∧
        ((x ∈ U₂ ↔ y ∉ U₂) ∧ (x ∈ U₂ ↔ z ∉ U₂))

def Forbids (H : Finset (Finset ℕ)) : Prop :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ Finset.range 171, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ Finset.range 171, m x

def CompleteAt (x : ℕ) : Prop :=
  4 ≤ needP x (c x 0) (c x 1) ∧ 4 ≤ needP x (c x 0) (c x 2) ∧
  4 ≤ needP x (c x 1) (c x 2)

def flaw (x : ℕ) :=
  if (C (c x 0)).card = 3 ∧ (C (c x 1)).card = 3 ∧ (C (c x 2)).card = 3 ∧
     ¬ (4 ≤ needP x (c x 0) (c x 1) ∧ 4 ≤ needP x (c x 0) (c x 2) ∧
        4 ≤ needP x (c x 1) (c x 2)) then 1 else 0

set_option maxHeartbeats 100000000 in
lemma flawSum : (∑ x ∈ range 171, flaw x) = 6 := by decide +kernel

set_option maxHeartbeats 10000000 in
lemma shortSum : (∑ i ∈ range 173, if (C i).card = 2 then 1 else 0) = 6 := by
  decide +kernel

-- Specialise the pair argument in Jy04Aux.need_le to keep the three bounds.
set_option maxHeartbeats 2000000 in
lemma demands (H : Finset (Finset ℕ)) (ht3 : Separates H) (x : ℕ)
    (hx : x < 171) (good : CompleteAt x) :
    (4 ≤ ∑ E ∈ fresh H, opp E x (c x 0) * opp E x (c x 1)) ∧
    (4 ≤ ∑ E ∈ fresh H, opp E x (c x 0) * opp E x (c x 2)) ∧
    (4 ≤ ∑ E ∈ fresh H, opp E x (c x 1) * opp E x (c x 2)) := by
  set B := (Finset.range 173).image C with hB
  set X := H.filter (fun U => U ∉ B) with hXdef
  have memX : ∀ U, U ∈ X ↔ U ∈ H ∧ U ∉ B := fun U => Finset.mem_filter
  have allKey : ∀ x, x < 171 → ∀ u v a b t : ℕ, u ∈ C a → v ∈ C b → x ∈ C a → x ∈ C b →
      (∀ i < 173, x ∈ C i → i = a ∨ i = b ∨ i = t) → a < 173 → b < 173 → u ≠ x → v ≠ x →
      adjB u v = false → ∃ E ∈ X, (u ∈ E ↔ x ∉ E) ∧ (v ∈ E ↔ x ∉ E) := by
    intro x hx u v a b t hu hv hxa hxb hcx la lb hux hvx hadj
    have hu171 := hCsub a la u hu
    have hv171 := hCsub b lb v hv
    have huv : u ≠ v := by
      rintro rfl
      simp [adjB] at hadj
    obtain ⟨U₁, hU₁, U₂, hU₂, hne, s1, s2⟩ :=
      ht3 x hx u hu171 v hv171 (Ne.symm hux) (Ne.symm hvx) huv
    have hbase_sep : ∀ U, U ∈ B → ((x ∈ U ↔ u ∉ U) ∧ (x ∈ U ↔ v ∉ U)) → U = C t := by
      intro U hUB hs
      rw [hB, Finset.mem_image] at hUB
      obtain ⟨i, hi, rfl⟩ := hUB
      rw [Finset.mem_range] at hi
      by_cases hxi : x ∈ C i
      · rcases hcx i hi hxi with rfl | rfl | rfl
        · exact absurd hu (hs.1.1 hxi)
        · exact absurd hv (hs.2.1 hxi)
        · rfl
      · have hui : u ∈ C i := by
          by_contra h
          exact hxi (hs.1.2 h)
        have hvi : v ∈ C i := by
          by_contra h
          exact hxi (hs.2.2 h)
        exfalso
        have k1 := hcof i hi u hui
        have k2 := hcof i hi v hvi
        simp only [adjB, decide_eq_false_iff_not] at hadj
        rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;> omega
    by_cases h1 : U₁ ∈ B
    · by_cases h2 : U₂ ∈ B
      · exact absurd ((hbase_sep U₁ h1 s1).trans (hbase_sep U₂ h2 s2).symm) hne
      · exact ⟨U₂, (memX U₂).2 ⟨hU₂, h2⟩, iff_swap_not s2.1, iff_swap_not s2.2⟩
    · exact ⟨U₁, (memX U₁).2 ⟨hU₁, h1⟩, iff_swap_not s1.1, iff_swap_not s1.2⟩
  have key := allKey x hx
  obtain ⟨h0, h1, h2, l0, l1, l2, n01, n02, n12⟩ := hin x hx
  have hP : ∀ a b t, x ∈ C a → x ∈ C b → (∀ i < 173, x ∈ C i → i = a ∨ i = b ∨ i = t) →
      a < 173 → b < 173 → needP x a b ≤ ∑ E ∈ X, opp E x a * opp E x b := by
    intro a b t ha hb hcx la lb
    have hrhs : ∑ E ∈ X, opp E x a * opp E x b =
        ∑ u ∈ C a, ∑ v ∈ C b, ∑ E ∈ X, (if u ≠ x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0) *
          (if v ≠ x ∧ (v ∈ E ↔ x ∉ E) then 1 else 0) := by
      simp only [opp, oppS, Finset.sum_mul_sum]
      rw [Finset.sum_comm (s := X) (t := C a)]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    rw [hrhs]
    unfold needP
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    split_ifs with hc
    · obtain ⟨hux, hvx, hadj⟩ := hc
      obtain ⟨E, hE, he1, he2⟩ := key u v a b t hu hv ha hb hcx la lb hux hvx hadj
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun E => (if u ≠ x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0) *
          (if v ≠ x ∧ (v ∈ E ↔ x ∉ E) then 1 else 0)) (fun _ _ => Nat.zero_le _) hE)
      simp [hux, hvx, he1, he2]
    · exact Nat.zero_le _
  have hc : ∀ i < 173, x ∈ C i → i = c x 0 ∨ i = c x 1 ∨ i = c x 2 :=
    fun i hi hxi => hcof i hi x hxi
  have e01 := hP (c x 0) (c x 1) (c x 2) h0 h1 hc l0 l1
  have e02 := hP (c x 0) (c x 2) (c x 1) h0 h2
    (fun i hi hxi => by rcases hc i hi hxi with h | h | h <;> simp [h]) l0 l2
  have e12 := hP (c x 1) (c x 2) (c x 0) h1 h2
    (fun i hi hxi => by rcases hc i hi hxi with h | h | h <;> simp [h]) l1 l2
  exact ⟨good.1.trans e01, good.2.1.trans e02, good.2.2.trans e12⟩

def tiny (E : Finset ℕ) :=
  if E.card ≤ 2 then E else
  if (range 171 \ E).card ≤ 2 then range 171 \ E else ∅

lemma tinyCard (E : Finset ℕ) : (tiny E).card ≤ 2 := by
  unfold tiny
  split_ifs with ha hb
  · exact ha
  · exact hb
  · simp

lemma oppositeTiny (E : Finset ℕ) (x y : ℕ) (hx : x < 171) (hy : y < 171)
    (hs : E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2)
    (hn : x ∉ tiny E) (ho : y ∈ E ↔ x ∉ E) : y ∈ tiny E := by
  unfold tiny at hn ⊢
  by_cases he : E.card ≤ 2
  · rw [ite_eq_left he] at hn ⊢
    exact ho.mpr hn
  · rw [ite_eq_right he, ite_eq_left (hs.resolve_left he)] at hn ⊢
    have hxe : x ∈ E := by
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨mem_range.mpr hx, hh⟩)
    exact mem_sdiff.mpr ⟨mem_range.mpr hy, fun h => ho.mp h hxe⟩

-- The large-side case uses the four balanced rows of Jy04Aux.main_aux.
set_option maxHeartbeats 4000000 in
lemma noThree (H : Finset (Finset ℕ)) (hHsub : ∀ U ∈ H, U ⊆ range 171)
    (hnf : Forbids H) (x : ℕ) (hx : x < 171)
    (k0 : C (c x 0) ∈ H) (k1 : C (c x 1) ∈ H) (k2 : C (c x 2) ∈ H)
    (E : Finset ℕ) (he : E ∈ fresh H) (hout : x ∉ tiny E) :
    opp E x (c x 0) = 0 ∨ opp E x (c x 1) = 0 ∨ opp E x (c x 2) = 0 := by
  unfold fresh at he
  obtain ⟨hEH, hEB⟩ := Finset.mem_filter.mp he
  have hED := hHsub E hEH
  by_contra hne0
  have hne : opp E x (c x 0) ≠ 0 ∧ opp E x (c x 1) ≠ 0 ∧ opp E x (c x 2) ≠ 0 := by omega
  obtain ⟨h0, h1, h2, l0, l1, l2, -⟩ := hin x hx
  obtain ⟨L01, L02, L12⟩ := hlin x hx
  obtain ⟨u0, hu0, hu0x, hu0E⟩ := oppS_pos hne.1
  obtain ⟨u1, hu1, hu1x, hu1E⟩ := oppS_pos hne.2.1
  obtain ⟨u2, hu2, hu2x, hu2E⟩ := oppS_pos hne.2.2
  by_cases hs : E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2
  · have r0 := oppositeTiny E x u0 hx (hCsub _ l0 _ hu0) hs hout hu0E
    have r1 := oppositeTiny E x u1 hx (hCsub _ l1 _ hu1) hs hout hu1E
    have r2 := oppositeTiny E x u2 hx (hCsub _ l2 _ hu2) hs hout hu2E
    have d01 : u0 ≠ u1 := fun e => hu0x (L01 u0 hu0 (e.symm ▸ hu1))
    have d02 : u0 ≠ u2 := fun e => hu0x (L02 u0 hu0 (e.symm ▸ hu2))
    have d12 : u1 ≠ u2 := fun e => hu1x (L12 u1 hu1 (e.symm ▸ hu2))
    have sub : ({u0, u1, u2} : Finset ℕ) ⊆ tiny E := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h3 := card_le_card sub
    rw [card_insert_of_notMem (by simp [d01, d02]), card_pair d12] at h3
    have := tinyCard E
    omega
  have hs1 : 3 ≤ E.card := by omega
  have hs2 : 3 ≤ (range 171 \ E).card := by omega
  have sub : ∀ i, i < 173 → (C i).erase x ⊆ Finset.range 171 := fun i hi y hy =>
    Finset.mem_range.2 (hCsub i hi y (Finset.mem_of_mem_erase hy))
  have cardle : ∀ i, i < 173 → x ∈ C i → ((C i).erase x).card ≤ 2 := by
    intro i hi hxi
    rw [Finset.card_erase_of_mem hxi]
    rcases hCcard i hi with h | h <;> omega
  have dj : ∀ i j, (∀ y ∈ C i, y ∈ C j → y = x) →
      Disjoint ((C i).erase x) ((C j).erase x) := by
    intro i j h
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact Finset.ne_of_mem_erase hy
      (h y (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hy'))
  have nsub : ∀ (i u : ℕ) (E' : Finset ℕ), u ∈ C i → u ≠ x → u ∉ E' →
      ¬ (C i).erase x ⊆ E' := fun i u E' hu hux hu' hs =>
    hu' (hs (Finset.mem_erase.2 ⟨hux, hu⟩))
  have main_bal : ∀ E' : Finset ℕ, x ∈ E' → 3 ≤ E'.card →
      u0 ∉ E' → u1 ∉ E' → u2 ∉ E' →
      ∃ m : ℕ → ℝ, (∀ y ∈ Finset.range 171, 0 < m y) ∧
        2 * (∑ y ∈ C (c x 0), m y) = ∑ y ∈ Finset.range 171, m y ∧
        2 * (∑ y ∈ C (c x 1), m y) = ∑ y ∈ Finset.range 171, m y ∧
        2 * (∑ y ∈ C (c x 2), m y) = ∑ y ∈ Finset.range 171, m y ∧
        2 * (∑ y ∈ E', m y) = ∑ y ∈ Finset.range 171, m y := by
    intro E' hxE' hE'3 nu0 nu1 nu2
    obtain ⟨m, hpos, q0, q1, q2, q3⟩ := balance_exists (Finset.range 171)
      ((C (c x 0)).erase x) ((C (c x 1)).erase x) ((C (c x 2)).erase x) E' x
      (sub _ l0) (sub _ l1) (sub _ l2) (Finset.mem_range.2 hx)
      (Finset.notMem_erase x _) (Finset.notMem_erase x _) (Finset.notMem_erase x _)
      (dj _ _ L01) (dj _ _ L02) (dj _ _ L12)
      (cardle _ l0 h0) (cardle _ l1 h1) (cardle _ l2 h2) hxE' hE'3
      (nsub _ _ _ hu0 hu0x nu0) (nsub _ _ _ hu1 hu1x nu1) (nsub _ _ _ hu2 hu2x nu2)
    rw [Finset.insert_erase h0] at q0
    rw [Finset.insert_erase h1] at q1
    rw [Finset.insert_erase h2] at q2
    exact ⟨m, hpos, q0, q1, q2, q3⟩
  obtain ⟨m, hpos, q0, q1, q2, qE⟩ : ∃ m : ℕ → ℝ, (∀ y ∈ Finset.range 171, 0 < m y) ∧
      2 * (∑ y ∈ C (c x 0), m y) = ∑ y ∈ Finset.range 171, m y ∧
      2 * (∑ y ∈ C (c x 1), m y) = ∑ y ∈ Finset.range 171, m y ∧
      2 * (∑ y ∈ C (c x 2), m y) = ∑ y ∈ Finset.range 171, m y ∧
      2 * (∑ y ∈ E, m y) = ∑ y ∈ Finset.range 171, m y := by
    by_cases hxE : x ∈ E
    · exact main_bal E hxE hs1 (fun h => (hu0E.1 h) hxE) (fun h => (hu1E.1 h) hxE)
        (fun h => (hu2E.1 h) hxE)
    · have nin : ∀ u, (u ∈ E ↔ x ∉ E) → u ∉ Finset.range 171 \ E := fun u hu h =>
        (Finset.mem_sdiff.1 h).2 (hu.2 hxE)
      obtain ⟨m, hpos, q0, q1, q2, q3⟩ := main_bal (Finset.range 171 \ E)
        (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hx, hxE⟩) hs2
        (nin u0 hu0E) (nin u1 hu1E) (nin u2 hu2E)
      refine ⟨m, hpos, q0, q1, q2, ?_⟩
      have := Finset.sum_sdiff hED (f := m)
      linarith
  have hEne : ∀ k, k < 173 → C k ≠ E := fun k hk h =>
    hEB (h ▸ Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
  have cne : ∀ i j, i < 173 → (∀ y ∈ C i, y ∈ C j → y = x) → C i ≠ C j := by
    intro i j hi h heq
    have hsub : C i ⊆ {x} := fun y hy =>
      Finset.mem_singleton.2 (h y hy (heq ▸ hy))
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    rcases hCcard i hi with h' | h' <;> omega
  have m01 := cne _ _ l0 L01
  have m02 := cne _ _ l0 L02
  have m12 := cne _ _ l1 L12
  have mE0 := hEne _ l0
  have mE1 := hEne _ l1
  have mE2 := hEne _ l2
  apply hnf
  refine ⟨{C (c x 0), C (c x 1), C (c x 2), E}, ?_, ?_, m, hpos, ?_⟩
  · rw [Finset.mem_powerset]
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [m01, m02, mE0]),
      Finset.card_insert_of_notMem (by simp [m12, mE1]), Finset.card_pair mE2]
  · intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl <;> assumption

lemma tripleRow (p q r : ℕ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (E : Finset ℕ) :
    hit (oppS {p,q,r} E p) = hit (oppS {p,q,r} E q) ∧
    hit (oppS {p,q,r} E p) = hit (oppS {p,q,r} E r) ∧
    iso (oppS {p,q,r} E p) + iso (oppS {p,q,r} E q) + iso (oppS {p,q,r} E r) =
      hit (oppS {p,q,r} E p) := by
  have hp : p ∉ ({q,r} : Finset ℕ) := by simp [hpq, hpr]
  have hq : q ∉ ({r} : Finset ℕ) := by simp [hqr]
  simp only [oppS, sum_insert hp, sum_insert hq, sum_singleton]
  by_cases hpE : p ∈ E <;> by_cases hqE : q ∈ E <;> by_cases hrE : r ∈ E <;>
    simp [iso, hit, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr, hpE, hqE, hrE]

lemma tripleScore (X : Finset (Finset ℕ)) (hX : X.card ≤ 6) (S : Finset ℕ)
    (hS : S.card = 3) :
    (∑ x ∈ S, scores X (fun E => oppS S E x)) = 18 := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hS
  have hp : p ∉ ({q,r} : Finset ℕ) := by simp [hpq, hpr]
  have hq : q ∉ ({r} : Finset ℕ) := by simp [hqr]
  have hrow := tripleRow p q r hpq hpr hqr
  have eq1 := Finset.sum_congr (show X = X from rfl) (fun E _ => (hrow E).1)
  have eq2 := Finset.sum_congr (show X = X from rfl) (fun E _ => (hrow E).2.1)
  have eq3 := Finset.sum_congr (show X = X from rfl) (fun E _ => (hrow E).2.2)
  rw [sum_add_distrib, sum_add_distrib] at eq3
  have bound : (∑ E ∈ X, hit (oppS {p,q,r} E p)) ≤ 6 := by
    calc
      _ ≤ ∑ _E ∈ X, 1 := Finset.sum_le_sum (fun _ _ => by unfold hit; split <;> omega)
      _ ≤ 6 := by simpa using hX
  rw [sum_insert hp, sum_insert hq, sum_singleton]
  simp only [scores]
  rw [← eq1, ← eq2]
  unfold pts
  split_ifs <;> omega

def pay (H : Finset (Finset ℕ)) (b x i : ℕ) :=
  if (C i).card = 3 ∧ C i ∈ H then scores (fresh H) (fun E => opp E x i)
  else 21 + b

def star (g : ℕ → ℕ → ℕ) (x : ℕ) :=
  g x (c x 0) + g x (c x 1) + g x (c x 2)

lemma payCell (H : Finset (Finset ℕ)) (hX : (fresh H).card ≤ 6)
    (b i : ℕ) (hi : i ∈ range 173) :
    (∑ x ∈ C i, pay H b x i) ≤ 6*(C i).card +
      (15+b)*(2*(if (C i).card = 2 then 1 else 0) + 3*(if C i ∉ H then 1 else 0)) := by
  by_cases valid : (C i).card = 3 ∧ C i ∈ H
  · simp only [pay, ite_eq_left valid, opp]
    rw [tripleScore (fresh H) hX (C i) valid.1, valid.1]
    exact Nat.le_add_right 18 _
  simp only [pay, ite_eq_right valid, sum_const, smul_eq_mul]
  rcases hCcard i (mem_range.mp hi) with h2 | h3
  · by_cases hh : C i ∈ H <;> simp [h2, hh] <;> omega
  · have hh : C i ∉ H := fun he => valid ⟨h3, he⟩
    simp [h3, hh]
    omega

lemma payTotal (H : Finset (Finset ℕ)) (hX : (fresh H).card ≤ 6)
    (hR : ((range 173).filter (fun i => C i ∉ H)).card ≤ 4) (b : ℕ) :
    (∑ x ∈ range 171, star (pay H b) x) ≤ 3078 + (15+b)*24 := by
  unfold star
  rw [regroup]
  have hh := Finset.sum_le_sum (payCell H hX b)
  have count : (∑ i ∈ range 173, if C i ∉ H then 1 else 0) ≤ 4 := by
    rw [← Finset.sum_filter]
    simpa using hR
  have size := hqsum
  rw [← Finset.mul_sum] at size
  have total : (∑ i ∈ range 173, (C i).card) = 513 := by omega
  simp only [sum_add_distrib, ← Finset.mul_sum, total, shortSum] at hh
  have mul := Nat.mul_le_mul_left (15+b)
    (show 2*6 + 3*(∑ i ∈ range 173, if C i ∉ H then 1 else 0) ≤ 24 from by omega)
  exact hh.trans (Nat.add_le_add (le_refl _) mul)

def spot (W : Finset ℕ) (x : ℕ) := if x ∈ W then 1 else 0
def faults (X : Finset (Finset ℕ)) (x : ℕ) := ∑ E ∈ X, spot (tiny E) x
def around (W : Finset ℕ) (_x i : ℕ) := ∑ y ∈ C i, spot W y

lemma spotSum (W : Finset ℕ) (hw : W.card ≤ 2) : (∑ x ∈ range 171, spot W x) ≤ 2 := by
  unfold spot
  rw [Finset.sum_ite_mem]
  have sub : range 171 ∩ W ⊆ W := fun _ hx => (Finset.mem_inter.mp hx).2
  simpa using (Finset.card_le_card sub).trans hw

lemma faultSum (X : Finset (Finset ℕ)) (hX : X.card ≤ 6) :
    (∑ x ∈ range 171, faults X x) ≤ 12 := by
  unfold faults
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _E ∈ X, 2 := Finset.sum_le_sum (fun E _ => spotSum _ (tinyCard E))
    _ ≤ 12 := by rw [sum_const, smul_eq_mul]; omega

lemma aroundSum (W : Finset ℕ) (hw : W.card ≤ 2) :
    (∑ x ∈ range 171, star (around W) x) ≤ 18 := by
  unfold star
  rw [regroup]
  have eq := regroup (fun y _ => spot W y)
  simp only [sum_add_distrib] at eq
  have h := spotSum W hw
  calc
    _ ≤ ∑ i ∈ range 173, 3*(∑ y ∈ C i, spot W y) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold around
      rw [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      rcases hCcard i (mem_range.mp hi) with h' | h' <;> omega
    _ ≤ 18 := by rw [← Finset.mul_sum, ← eq]; omega

lemma clearTiny (X : Finset (Finset ℕ)) (x : ℕ) (hf : faults X x = 0)
    (E : Finset ℕ) (he : E ∈ X) : x ∉ tiny E := by
  intro h
  have hh : spot (tiny E) x ≤ faults X x :=
    Finset.single_le_sum (f := fun F => spot (tiny F) x) (fun _ _ => Nat.zero_le _) he
  rw [hf, spot, ite_eq_left h] at hh
  omega

lemma away (E : Finset ℕ) (x i : ℕ) (hx : x < 171) (hi : i < 173)
    (hs : E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2) (hout : x ∉ tiny E)
    (ha : around (tiny E) x i = 0) : opp E x i = 0 := by
  by_contra h
  obtain ⟨y, hy, _, ho⟩ := oppS_pos h
  have hmem := oppositeTiny E x y hx (hCsub _ hi _ hy) hs hout ho
  have hh : spot (tiny E) y ≤ around (tiny E) x i :=
    Finset.single_le_sum (f := spot (tiny E)) (fun _ _ => Nat.zero_le _) hy
  rw [ha, spot, ite_eq_left hmem] at hh
  omega

def loadAt (E : Finset ℕ) (x : ℕ) :=
  live (opp E x (c x 0)) (opp E x (c x 1)) (opp E x (c x 2))

lemma loadBound (X : Finset (Finset ℕ)) (x : ℕ) :
    (∑ E ∈ X, loadAt E x) ≤ X.card := by
  calc
    _ ≤ ∑ _E ∈ X, 1 := by
      apply Finset.sum_le_sum
      intro E _
      unfold loadAt live hit
      split <;> omega
    _ = _ := by simp

lemma loadFive (X : Finset (Finset ℕ)) (hX : X.card ≤ 6) (x : ℕ) (hx : x < 171)
    (hf : faults X x = 0) (E : Finset ℕ) (he : E ∈ X)
    (hs : E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2)
    (ha : star (around (tiny E)) x = 0) :
    (∑ F ∈ X, loadAt F x) ≤ 5 := by
  have hn := clearTiny X x hf E he
  obtain ⟨_, _, _, l0, l1, l2, _⟩ := hin x hx
  unfold star at ha
  have zero : loadAt E x = 0 := by
    unfold loadAt
    rw [away E x _ hx l0 hs hn (by omega), away E x _ hx l1 hs hn (by omega),
      away E x _ hx l2 hs hn (by omega)]
    rfl
  rw [← Finset.add_sum_erase X (fun F => loadAt F x) he, zero, zero_add]
  apply (loadBound _ _).trans
  rw [Finset.card_erase_of_mem he]
  omega

def Mode (X : Finset (Finset ℕ)) (b : ℕ) (W : Finset ℕ) : Prop :=
  b = 0 ∨ (b = 5 ∧ ∃ E ∈ X, (E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2) ∧ W = tiny E)

set_option maxHeartbeats 3000000 in
lemma point (H : Finset (Finset ℕ)) (hHsub : ∀ U ∈ H, U ⊆ range 171)
    (hX : (fresh H).card ≤ 6) (ht3 : Separates H) (hnf : Forbids H)
    (b : ℕ) (W : Finset ℕ) (mode : Mode (fresh H) b W) (x : ℕ) (hx' : x ∈ range 171) :
    21 + b ≤ star (pay H b) x + (21+b)*flaw x +
      26*faults (fresh H) x + b*star (around W) x := by
  have hx := mem_range.mp hx'
  have hb : b ≤ 5 := by
    rcases mode with h | ⟨h, _⟩ <;> omega
  by_cases hf : faults (fresh H) x = 0
  case neg =>
    omega
  by_cases hg : flaw x = 0
  case neg =>
    have hh := Nat.mul_le_mul_left (21+b) (show 1 ≤ flaw x by omega)
    rw [mul_one] at hh
    omega
  by_cases a0 : (C (c x 0)).card = 3 ∧ C (c x 0) ∈ H
  case neg =>
    have z : pay H b x (c x 0) = 21+b := by
      unfold pay
      rw [ite_eq_right a0]
    unfold star
    omega
  by_cases a1 : (C (c x 1)).card = 3 ∧ C (c x 1) ∈ H
  case neg =>
    have z : pay H b x (c x 1) = 21+b := by
      unfold pay
      rw [ite_eq_right a1]
    unfold star
    omega
  by_cases a2 : (C (c x 2)).card = 3 ∧ C (c x 2) ∈ H
  case neg =>
    have z : pay H b x (c x 2) = 21+b := by
      unfold pay
      rw [ite_eq_right a2]
    unfold star
    omega
  have good : CompleteAt x := by
    by_contra h
    unfold CompleteAt at h
    unfold flaw at hg
    split at hg
    · omega
    · rename_i hn
      exact hn ⟨a0.1, a1.1, a2.1, h⟩
  obtain ⟨h0, h1, h2, l0, l1, l2, _⟩ := hin x hx
  obtain ⟨d01, d02, d12⟩ := demands H ht3 x hx good
  have res : 21 ≤ star (pay H b) x ∧
      ((∑ E ∈ fresh H, loadAt E x) ≤ 5 → 26 ≤ star (pay H b) x) := by
    simp only [star, pay, ite_eq_left a0, ite_eq_left a1, ite_eq_left a2]
    exact localScore (fresh H) (fun E => opp E x (c x 0)) (fun E => opp E x (c x 1))
      (fun E => opp E x (c x 2))
      (fun E he => ⟨opp_le E x _ l0 h0, opp_le E x _ l1 h1, opp_le E x _ l2 h2,
        noThree H hHsub hnf x hx a0.2 a1.2 a2.2 E he (clearTiny _ x hf E he)⟩)
      d01 d02 d12 ((loadBound _ x).trans hX)
  have base := res.1
  rcases mode with h | ⟨h, E, he, hs, rfl⟩
  · omega
  · subst b
    by_cases ha : star (around (tiny E)) x = 0
    · have high := res.2 (loadFive _ hX x hx hf E he hs ha)
      omega
    · omega

set_option maxHeartbeats 2000000 in
lemma budget (H : Finset (Finset ℕ)) (hHsub : ∀ U ∈ H, U ⊆ range 171)
    (hX : (fresh H).card ≤ 6)
    (hR : ((range 173).filter (fun i => C i ∉ H)).card ≤ 4)
    (ht3 : Separates H) (hnf : Forbids H)
    (b : ℕ) (W : Finset ℕ) (mode : Mode (fresh H) b W) (hw : W.card ≤ 2) :
    171*(21+b) ≤ 3078 + (15+b)*24 + (21+b)*6 +
      26*(∑ x ∈ range 171, faults (fresh H) x) + b*18 := by
  have h := Finset.sum_le_sum (point H hHsub hX ht3 hnf b W mode)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul, card_range,
    flawSum] at h
  have p := payTotal H hX hR b
  have a := Nat.mul_le_mul_left b (aroundSum W hw)
  omega

theorem impossible (H : Finset (Finset ℕ)) (hHsub : ∀ U ∈ H, U ⊆ range 171)
    (hX : (fresh H).card ≤ 6)
    (hR : ((range 173).filter (fun i => C i ∉ H)).card ≤ 4)
    (ht3 : Separates H) (hnf : Forbids H) : False := by
  by_cases hs : ∃ E ∈ fresh H, E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2
  · obtain ⟨E, he, hs⟩ := hs
    have h := budget H hHsub hX hR ht3 hnf 5 (tiny E)
      (Or.inr ⟨rfl, E, he, hs, rfl⟩) (tinyCard E)
    have f := faultSum _ hX
    omega
  · have zero : (∑ x ∈ range 171, faults (fresh H) x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      unfold faults
      apply Finset.sum_eq_zero
      intro E he
      have big : ¬ (E.card ≤ 2 ∨ (range 171 \ E).card ≤ 2) := fun hh => hs ⟨E, he, hh⟩
      have a : ¬ E.card ≤ 2 := fun hh => big (Or.inl hh)
      have b : ¬ (range 171 \ E).card ≤ 2 := fun hh => big (Or.inr hh)
      simp [spot, tiny, a, b]
    have h := budget H hHsub hX hR ht3 hnf 0 ∅ (Or.inl rfl) (by simp)
    omega

end JY05Count

theorem Conjectures.Cuts.Refute5d9d97ae427eafc87052a566 : ¬ (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  (H ∩ base).card = 169 ∧ (∀ U ∈ H, Even (U ∩ S).card) ∧
  test3 D H ∧ noFour D H ∧ ∀ E ∈ H, full D (H.erase E)) := by
  intro h
  obtain ⟨H, hHsub, hcard, hret, _, ht3, hnf, _⟩ := h
  let D := Finset.range 171
  let tape := Jy04Aux.TAPE
  let cell := fun i : ℕ => D.filter fun x =>
    ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
  let base := (Finset.range 173).image cell
  change (H ∩ base).card = 169 at hret
  have hD : D = Finset.range 171 := rfl
  have htape : tape = Jy04Aux.TAPE := rfl
  have hcell : ∀ i < 173, cell i = Jy04Aux.C i := by
    intro i hi
    ext x
    simp only [cell, Finset.mem_filter, hD, htape, Finset.mem_range]
    constructor
    · rintro ⟨hx, j, hj, hb⟩
      rw [Jy04Aux.hbyte i hi j hj] at hb
      exact (Jy04Aux.hmemC i hi x hx).1 ⟨j, hj, hb⟩
    · intro hx
      have hx' := Jy04Aux.hCsub i hi x hx
      obtain ⟨j, hj, hb⟩ := (Jy04Aux.hmemC i hi x hx').2 hx
      exact ⟨hx', j, hj, by rw [Jy04Aux.hbyte i hi j hj]; exact hb⟩
  have hbase : base = (Finset.range 173).image Jy04Aux.C := by
    show (Finset.range 173).image cell = _
    exact Finset.image_congr (fun i hi => hcell i (Finset.mem_range.1 hi))
  apply JY05Count.impossible H
  · intro U hU
    exact Finset.mem_powerset.1 (hHsub hU)
  · unfold JY05Count.fresh
    have h1 : (H.filter (fun U => U ∈ (Finset.range 173).image Jy04Aux.C)).card +
        (H.filter (fun U => U ∉ (Finset.range 173).image Jy04Aux.C)).card = H.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (H ∩ base).card ≤
        (H.filter (fun U => U ∈ (Finset.range 173).image Jy04Aux.C)).card := by
      apply Finset.card_le_card
      intro U hU
      rw [Finset.mem_inter, hbase] at hU
      exact Finset.mem_filter.2 hU
    omega
  · have h1 : H ∩ base ⊆
        ((Finset.range 173).filter (fun i => Jy04Aux.C i ∈ H)).image Jy04Aux.C := by
      intro U hU
      rw [Finset.mem_inter, hbase, Finset.mem_image] at hU
      obtain ⟨hUH, i, hi, rfl⟩ := hU
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, hUH⟩, rfl⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    have h3 : ((Finset.range 173).filter (fun i => Jy04Aux.C i ∈ H)).card +
        ((Finset.range 173).filter (fun i => Jy04Aux.C i ∉ H)).card = (Finset.range 173).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_range] at h3
    omega
  · intro x hx y hy z hz hxy hxz hyz
    have h := ht3 x (show x ∈ Finset.range 171 from Finset.mem_range.2 hx)
      y (show y ∈ Finset.range 171 from Finset.mem_range.2 hy)
      z (show z ∈ Finset.range 171 from Finset.mem_range.2 hz) hxy hxz hyz
    obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.1 h
    rw [Finset.mem_filter] at hU₁ hU₂
    exact ⟨U₁, hU₁.1, U₂, hU₂.1, hne, hU₁.2, hU₂.2⟩
  · exact hnf
