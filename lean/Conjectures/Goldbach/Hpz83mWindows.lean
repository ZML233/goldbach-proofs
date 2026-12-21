import Mathlib


namespace HpzPerturb
open Finset Module
noncomputable section

variable {m n : ℕ}
abbrev Cell (m n : ℕ) := Fin m × Fin n
abbrev Table (m n : ℕ) := Fin m → Fin n → ℝ

def frac (x : Table m n) : Finset (Cell m n) :=
  univ.filter fun p => 0 < x p.1 p.2 ∧ x p.1 p.2 < 1

def rows (S : Finset (Cell m n)) := S.image Prod.fst
def cols (S : Finset (Cell m n)) := S.image Prod.snd
def fixed (S : Finset (Cell m n)) : Finset (Fin n) :=
  univ.filter fun j => 1 < (S.filter fun p => p.2 = j).card

def support (d : Table m n) : Finset (Cell m n) :=
  univ.filter fun p => d p.1 p.2 ≠ 0

@[simp] lemma mem_frac {x : Table m n} {i : Fin m} {j : Fin n} :
    (i,j) ∈ frac x ↔ 0 < x i j ∧ x i j < 1 := by simp [frac]

@[simp] lemma mem_support {d : Table m n} {i : Fin m} {j : Fin n} :
    (i,j) ∈ support d ↔ d i j ≠ 0 := by simp [support]

def Dir (C : Finset (Fin n)) (d : Table m n) : Prop :=
  (support d).Nonempty ∧ (∀ i, ∑ j, d i j = 0) ∧ ∀ j ∈ C, ∑ i, d i j = 0

def expand (S : Finset (Cell m n)) (u : ↥S → ℝ) : Table m n :=
  fun i j => if h : (i,j) ∈ S then u ⟨(i,j),h⟩ else 0

def equations (S : Finset (Cell m n)) (R : Finset (Fin m)) (C : Finset (Fin n)) :
    (↥S → ℝ) →ₗ[ℝ] ((↥R → ℝ) × (↥C → ℝ)) where
  toFun u := (fun i => ∑ j, expand S u i j, fun j => ∑ i, expand S u i j)
  map_add' u v := by
    have h (i : Fin m) (j : Fin n) :
        expand S (u + v) i j = expand S u i j + expand S v i j := by
      by_cases he : (i,j) ∈ S <;> simp [expand,he]
    ext <;> simp [h,sum_add_distrib]
  map_smul' a u := by
    have h (i : Fin m) (j : Fin n) :
        expand S (a • u) i j = a * expand S u i j := by
      by_cases he : (i,j) ∈ S <;> simp [expand,he]
    ext <;> simp [h,← mul_sum]

lemma col_outside {d : Table m n} {S : Finset (Cell m n)} (sub : support d ⊆ S)
    {j : Fin n} (miss : j ∉ cols S) : ∑ i, d i j = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra ne
  exact miss (mem_image.mpr ⟨(i,j),sub (mem_support.mpr ne),rfl⟩)

lemma kernel (S : Finset (Cell m n)) (R : Finset (Fin m)) (C : Finset (Fin n))
    (cover : ∀ p ∈ S, p.1 ∈ R) (size : R.card + C.card < S.card) :
    ∃ d : Table m n, support d ⊆ S ∧ Dir C d := by
  let L := equations S R C
  have h : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [finrank_prod,finrank_pi,Fintype.card_coe] using size
  obtain ⟨u,hu,ne⟩ := (Submodule.ne_bot_iff _).mp h
  have hz : L u = 0 := LinearMap.mem_ker.mp hu
  refine ⟨expand S u,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩ hp
    by_contra miss
    exact (mem_support.mp hp) (by simp [expand,miss])
  · by_contra he
    apply ne
    ext p
    obtain ⟨⟨i,j⟩,hij⟩ := p
    by_contra notzero
    exact he ⟨(i,j),mem_support.mpr (by simpa [expand,hij] using notzero)⟩
  · intro i
    by_cases hi : i ∈ R
    · exact congrFun (congrArg Prod.fst hz) ⟨i,hi⟩
    apply sum_eq_zero
    intro j _
    have h : (i,j) ∉ S := fun h => hi (cover _ h)
    simp [expand,h]
  · intro j hj
    exact congrFun (congrArg Prod.snd hz) ⟨j,hj⟩

end
end HpzPerturb
namespace HpzPerturb
open Finset Module
noncomputable section
variable {m n : ℕ}

def RowPairs (S : Finset (Cell m n)) : Prop :=
  ∀ i j, (i,j) ∈ S → ∃ j', j' ≠ j ∧ (i,j') ∈ S

def ColPairs (S : Finset (Cell m n)) (C : Finset (Fin n)) : Prop :=
  ∀ j ∈ cols S ∩ C, 1 < (S.filter fun p => p.2 = j).card

lemma row_count {S : Finset (Cell m n)} (h : RowPairs S) :
    2 * (rows S).card ≤ S.card := by
  have count := sum_card_fiberwise_eq_card_filter S (rows S) Prod.fst
  rw [filter_true_of_mem (fun a ha => show a.1 ∈ rows S from mem_image_of_mem _ ha)] at count
  rw [← count, mul_comm]
  calc
    (rows S).card * 2 = ∑ _i ∈ rows S, 2 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      rintro i hi
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hi
      obtain ⟨k,hk,hm⟩ := h i j hij
      apply one_lt_card.mpr
      exact ⟨(i,k),mem_filter.mpr ⟨hm,rfl⟩,(i,j),mem_filter.mpr ⟨hij,rfl⟩,
        fun e => hk (Prod.mk.inj e).2⟩

lemma col_count {S : Finset (Cell m n)} {C : Finset (Fin n)} (h : ColPairs S C) :
    2 * (cols S ∩ C).card + (cols S \ C).card ≤ S.card := by
  have count := sum_card_fiberwise_eq_card_filter S (cols S) Prod.snd
  rw [filter_true_of_mem (fun a ha => show a.2 ∈ cols S from mem_image_of_mem _ ha)] at count
  have aux : (∑ j ∈ cols S, (1 + if j ∈ C then 1 else 0 : ℕ)) ≤ S.card := by
    rw [← count]
    apply sum_le_sum
    intro j hj
    by_cases hc : j ∈ C
    · rw [ite_eq_left hc]
      exact h j (mem_inter.mpr ⟨hj,hc⟩)
    rw [ite_eq_right hc,add_zero]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  rw [sum_add_distrib,← sum_filter,show (cols S).filter (· ∈ C) = cols S ∩ C by ext; simp]
    at aux
  simp at aux
  have := card_sdiff_add_card_inter (cols S) C
  omega

lemma row_pairs_fraction {x : Table m n} (b : Fin m → ℕ)
    (bounds : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (sumrow : ∀ i, ∑ j, x i j = b i) : RowPairs (frac x) := by
  intro i j h
  by_contra! bad
  let u (k : Fin n) : ℕ := if x i k = 1 then 1 else 0
  have ints (k) (hk : k ∈ univ.erase j) : x i k = (u k : ℝ) := by
    have neg := mt (mem_frac (x := x) (i := i) (j := k)).mpr (bad k (mem_erase.mp hk).1)
    have ⟨hl,hu⟩ := bounds i k
    by_cases eq : x i k = 1
    · simp [u,eq]
    have eq' : x i k = 0 := by by_contra hn; exact neg ⟨lt_of_le_of_ne hl (Ne.symm hn),lt_of_le_of_ne hu eq⟩
    simp [u,eq']
  have hsum := sumrow i
  rw [← sum_erase_add _ _ (mem_univ j), sum_congr rfl ints,← Nat.cast_sum] at hsum
  obtain ⟨hp,hl⟩ := mem_frac.mp h
  let z := ∑ k ∈ univ.erase j, u k
  change (z : ℝ) + x i j = b i at hsum
  have lo : z < b i := by exact_mod_cast (show (z:ℝ) < b i by linarith)
  have hi : b i < z+1 := by exact_mod_cast (show (b i:ℝ) < (z:ℝ)+1 by linarith)
  omega

lemma pairs_dir {C : Finset (Fin n)} {d : Table m n} (hd : Dir C d) :
    RowPairs (support d) ∧ ColPairs (support d) C := by
  constructor
  · intro i j hj
    by_contra! bad
    have h := hd.2.1 i
    rw [sum_eq_single j (fun k _ hk => by simpa using bad k hk)
      (fun h => (h (mem_univ _)).elim)] at h
    exact (mem_support.mp hj) h
  intro j hj
  obtain ⟨hcol,hc⟩ := mem_inter.mp hj
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hcol
  by_contra h
  have z := hd.2.2 j hc
  have outside (k) (_ : k ∈ (univ : Finset (Fin m))) (hk : k ≠ i) : d k j = 0 := by
    by_contra hn
    exact h (one_lt_card.mpr ⟨(k,j),mem_filter.mpr ⟨mem_support.mpr hn,rfl⟩,
      (i,j),mem_filter.mpr ⟨hij,rfl⟩, fun e => hk (Prod.mk.inj e).1⟩)
  rw [sum_eq_single i outside (fun h => (h (mem_univ _)).elim)] at z
  exact (mem_support.mp hij) z

end
end HpzPerturb
namespace HpzPerturb
open Finset Module
noncomputable section
variable {m n : ℕ}

lemma extend_cols {S : Finset (Cell m n)} {C : Finset (Fin n)}
    {d : Table m n} (sub : support d ⊆ S) (h : Dir (cols S ∩ C) d) : Dir C d := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j hj
  by_cases hu : j ∈ cols S
  · exact h.2.2 _ (mem_inter.mpr ⟨hu,hj⟩)
  exact col_outside sub hu

lemma first_dir {S : Finset (Cell m n)} (ne : S.Nonempty) (pairs : RowPairs S) :
    ∃ d : Table m n, support d ⊆ S ∧ Dir (fixed S) d := by
  have nr := row_count pairs
  have nc := col_count (C := fixed S) (S := S)
    (fun _ hj => (mem_filter.mp (mem_inter.mp hj).2).2)
  have cover : ∀ p ∈ S, p.1 ∈ rows S := fun _ h => mem_image_of_mem _ h
  by_cases gap : (rows S).card + (cols S ∩ fixed S).card < S.card
  · obtain ⟨d,sub,dir⟩ := kernel S (rows S) (cols S ∩ fixed S) cover gap
    exact ⟨d,sub,extend_cols sub dir⟩
  have size : 0 < (cols S ∩ fixed S).card := by
    have := card_pos.mpr ne
    omega
  obtain ⟨j,hj⟩ := card_pos.mp size
  have bound : (rows S).card + ((cols S ∩ fixed S).erase j).card < S.card := by
    rw [card_erase_of_mem hj]
    omega
  obtain ⟨d,sub,dir⟩ := kernel S (rows S) _ cover bound
  refine ⟨d,sub,dir.1,dir.2.1,?_⟩
  have away (k : Fin n) (hk : k ≠ j) : ∑ i, d i k = 0 := by
    by_cases ht : k ∈ cols S
    · have hf : k ∈ fixed S := by
        by_contra miss
        have : 0 < (cols S \ fixed S).card :=
          card_pos.mpr ⟨k,mem_sdiff.mpr ⟨ht,miss⟩⟩
        omega
      exact dir.2.2 _ (mem_erase.mpr ⟨hk,mem_inter.mpr ⟨ht,hf⟩⟩)
    exact col_outside sub ht
  intro k _
  by_cases hk : k = j
  · subst k
    have hz : ∑ a, ∑ i, d i a = 0 := by
      rw [sum_comm]
      simp [dir.2.1]
    rw [sum_eq_single j (fun l _ h => away l h) (fun h => (h (mem_univ _)).elim)] at hz
    exact hz
  exact away k hk

lemma sparse_dir {S : Finset (Cell m n)} (ne : S.Nonempty) (pairs : RowPairs S) :
    ∃ d : Table m n, support d ⊆ S ∧ Dir (fixed S) d ∧
      (cols (support d) \ fixed S).card ≤ 2 := by
  classical
  let C := fixed S
  let good := fun U : Finset (Cell m n) =>
    ∃ d : Table m n, support d = U ∧ support d ⊆ S ∧ Dir C d
  let A := univ.filter good
  have ha (U) : U ∈ A ↔ good U := by simp [A]
  obtain ⟨w,hw,hw'⟩ := first_dir ne pairs
  obtain ⟨U,hU,hm⟩ := exists_min_image A Finset.card
    ⟨_,(ha _).mpr ⟨w,rfl,hw,hw'⟩⟩
  obtain ⟨d,rfl,sub,hd⟩ := (ha U).mp hU
  refine ⟨d,sub,hd,?_⟩
  change (cols (support d) \ C).card ≤ 2
  by_contra! many
  obtain ⟨hr,hc⟩ := pairs_dir hd
  have nr := row_count hr
  have nc := col_count hc
  obtain ⟨p,hp⟩ := hd.1
  have size : (rows (support d)).card + (cols (support d) ∩ C).card <
      ((support d).erase p).card := by
    rw [card_erase_of_mem hp]
    omega
  obtain ⟨e,es,he⟩ := kernel _ _ _ (fun u h => mem_image_of_mem _ (mem_of_mem_erase h)) size
  have sub' : support e ⊆ support d := es.trans (erase_subset _ _)
  have minor := hm _ ((ha _).mpr ⟨e,rfl,sub'.trans sub,extend_cols sub' he⟩)
  have small := card_le_card es
  rw [card_erase_of_mem hp] at small
  have := card_pos.mpr hd.1
  omega

end
end HpzPerturb
namespace HpzPerturb
open Finset
noncomputable section
variable {m n : ℕ}

def limit (x d : ℝ) : ℝ := if 0 < d then (1-x)/d else x/(-d)

lemma limit_pos {x d : ℝ} (h : 0 < x ∧ x < 1) (hd : d ≠ 0) : 0 < limit x d := by
  unfold limit
  split
  · exact div_pos (sub_pos.mpr h.2) (by assumption)
  · exact div_pos h.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) hd))

lemma within {x d t : ℝ} (h : 0 < x ∧ x < 1) (hd : d ≠ 0) (ht : 0 < t)
    (le : t ≤ limit x d) : 0 ≤ x + t * d ∧ x + t * d ≤ 1 := by
  unfold limit at le
  split at le
  next hp =>
    have := (le_div_iff₀ hp).mp le
    exact ⟨add_nonneg h.1.le (mul_nonneg ht.le hp.le),by linarith⟩
  next hn =>
    have neg := lt_of_le_of_ne (le_of_not_gt hn) hd
    have := (le_div_iff₀ (neg_pos.mpr neg)).mp le
    exact ⟨by linarith,by linarith [mul_neg_of_pos_of_neg ht neg,h.2]⟩

lemma at_edge {x d : ℝ} (hd : d ≠ 0) :
    x + limit x d * d = 0 ∨ x + limit x d * d = 1 := by
  unfold limit
  split
  · right
    rw [div_mul_cancel₀ _ hd]
    ring
  · left
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hd]
    ring

def shift (x d : Table m n) (a : ℝ) : Table m n := fun i j => x i j + a * d i j

lemma step {x d : Table m n}
    (bounds : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (sub : support d ⊆ frac x) (ne : (support d).Nonempty) :
    ∃ a : ℝ, 0 < a ∧ (∀ i j, 0 ≤ shift x d a i j ∧ shift x d a i j ≤ 1) ∧
      (frac (shift x d a)).card < (frac x).card := by
  let cost (p : Cell m n) := limit (x p.1 p.2) (d p.1 p.2)
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := exists_min_image (support d) cost ne
  let a := cost (i,j)
  have pos : 0 < a := limit_pos (mem_frac.mp (sub hij)) (mem_support.mp hij)
  refine ⟨a,pos,?_,?_⟩
  · intro k l
    by_cases h : d k l = 0
    · simpa [shift,h] using bounds k l
    have hs : (k,l) ∈ support d := mem_support.mpr h
    exact within (mem_frac.mp (sub hs)) h pos (hmin _ hs)
  have shrink : frac (shift x d a) ⊆ frac x := by
    rintro ⟨k,l⟩ h
    by_cases hd : d k l = 0
    · simpa [shift,hd] using h
    exact sub (mem_support.mpr hd)
  apply card_lt_card
  refine (ssubset_iff_of_subset shrink).mpr ⟨(i,j),sub hij,?_⟩
  intro h
  have ⟨hl,hr⟩ := mem_frac.mp h
  have edge : shift x d a i j = 0 ∨ shift x d a i j = 1 := at_edge (mem_support.mp hij)
  rcases edge with h0|h1 <;> linarith

end
end HpzPerturb
namespace HpzPerturb
open Finset
noncomputable section
variable {m n : ℕ}

def valid (b : Fin m → ℕ) (x : Table m n) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = b i) ∧ ∀ j, ∑ i, x i j ≤ 1

lemma bound {b : Fin m → ℕ} {x : Table m n} (hx : valid b x) (i : Fin m) (j : Fin n) :
    0 ≤ x i j ∧ x i j ≤ 1 :=
  ⟨hx.1 i j, (single_le_sum (s := univ) (f := fun l => x l j)
    (fun l _ => hx.1 l j) (mem_univ i)).trans (hx.2.2 j)⟩

lemma unchanged {x d : Table m n} {j : Fin n} (a : ℝ)
    (zero : ∑ i, d i j = 0) : ∑ i, shift x d a i j = ∑ i, x i j := by
  simp [shift,sum_add_distrib,← mul_sum,zero]

lemma feasible {b : Fin m → ℕ} {x d : Table m n} (hx : valid b x)
    (sub : support d ⊆ frac x) (hd : Dir (fixed (frac x)) d)
    {a : ℝ} (num : ∀ i j, 0 ≤ shift x d a i j ∧ shift x d a i j ≤ 1) :
    valid b (shift x d a) := by
  refine ⟨fun i j => (num i j).1,?_,?_⟩
  · intro i
    simp [shift,sum_add_distrib,← mul_sum,hd.2.1,hx.2.1]
  intro j
  by_cases zero : ∑ i, d i j = 0
  · rw [unchanged _ zero]
    exact hx.2.2 j
  have hf : j ∉ fixed (frac x) := fun hj => zero (hd.2.2 j hj)
  have some : ∃ i, d i j ≠ 0 := by
    by_contra! h
    exact zero (sum_eq_zero fun i _ => h i)
  obtain ⟨i,hi⟩ := some
  have hif : (i,j) ∈ frac x := sub (mem_support.mpr hi)
  have hpos := (mem_frac.mp hif).1
  have distinct (l : Fin m) (hl : l ≠ i) : (l,j) ∉ frac x := by
    intro hh
    apply hf
    exact mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr
      ⟨(l,j),mem_filter.mpr ⟨hh,rfl⟩,(i,j),mem_filter.mpr ⟨hif,rfl⟩,
        fun h => hl (Prod.mk.inj h).1⟩⟩
  have away (l : Fin m) (_ : l ∈ (univ : Finset (Fin m))) (hl : l ≠ i) :
      shift x d a l j = 0 := by
    have dl : d l j = 0 := by
      by_contra nh
      exact distinct l hl (sub (mem_support.mpr nh))
    have xl : x l j = 0 := by
      by_contra nh
      apply distinct l hl
      refine mem_frac.mpr ⟨lt_of_le_of_ne (hx.1 l j) (Ne.symm nh),?_⟩
      have le := single_le_sum (s := univ.erase i) (f := fun z => x z j)
        (fun z _ => hx.1 z j) (mem_erase.mpr ⟨hl,mem_univ _⟩)
      have full := hx.2.2 j
      rw [← sum_erase_add _ _ (mem_univ i)] at full
      linarith
    simp [shift,dl,xl]
  rw [sum_eq_single i away (fun h => (h (mem_univ _)).elim)]
  exact (num i j).2

lemma negative {d : Table m n} {C : Finset (Fin n)} (hd : Dir C d) : Dir C (-d) := by
  have same : support (-d) = support d := by ext ⟨i,j⟩; simp
  refine ⟨same.symm ▸ hd.1,?_,?_⟩
  · intro i
    simp [hd.2.1]
  intro j hj
  simp [hd.2.2 j hj]

end
end HpzPerturb
open HpzPerturb Finset

theorem hpzSplit :
    ∀ (m n : ℕ) (b : Fin m → ℕ),
      let C := fun (x : Fin m → Fin n → ℝ) j => ∑ i, x i j
      let ok := fun x : Fin m → Fin n → ℝ => (∀ i j, 0 ≤ x i j) ∧
        (∀ i, ∑ j, x i j = (b i : ℝ)) ∧ ∀ j, C x j ≤ 1
      let F := fun x : Fin m → Fin n → ℝ => Finset.univ.filter fun p : Fin m × Fin n =>
        0 < x p.1 p.2 ∧ x p.1 p.2 < 1
      ∀ x, ok x → (F x).Nonempty →
        ∃ y z t, ok y ∧ ok z ∧ (0:ℝ) < t ∧ t < 1 ∧
          (∀ i j, x i j = t*y i j + (1-t)*z i j) ∧
          (F y).card < (F x).card ∧ (F z).card < (F x).card ∧
          (Finset.univ.filter fun j => C y j ≠ C z j).card ≤ 2 := by
  classical
  intro m n b C ok F x hx ne
  change valid b x at hx
  change (frac x).Nonempty at ne
  obtain ⟨d,sub,hd,two⟩ := sparse_dir ne (row_pairs_fraction b (bound hx) hx.2.1)
  have neg : support (-d) ⊆ frac x := by
    have same : support (-d) = support d := by ext ⟨i,j⟩; simp
    exact same.symm ▸ sub
  obtain ⟨a,ha,ba,fa⟩ := step (bound hx) sub hd.1
  obtain ⟨c,hc,bc,fc⟩ := step (bound hx) neg (negative hd).1
  refine ⟨shift x d a,shift x (-d) c,c/(a+c),feasible hx sub hd ba,
    feasible hx neg (negative hd) bc,div_pos hc (by positivity),
    (div_lt_one (by positivity : 0 < a+c)).mpr (by linarith),?_,fa,fc,?_⟩
  · intro i j
    simp only [shift, Pi.neg_apply]
    have ne : a+c ≠ 0 := by positivity
    field_simp
    ring
  apply le_trans _ two
  apply card_le_card
  intro j hj
  have hh := (mem_filter.mp hj).2
  have nz : ∑ i, d i j ≠ 0 := by
    intro hz
    have nz' : ∑ i, (-d) i j = 0 := by simp [hz]
    apply hh
    exact (unchanged (x := x) a hz).trans (unchanged (x := x) c nz').symm
  exact mem_sdiff.mpr ⟨by
    by_contra h
    exact nz (col_outside (d := d) (S := support d) Subset.rfl h),
    fun hj => nz (hd.2.2 j hj)⟩



open Finset
noncomputable section
namespace HpzLaw

variable {m n : ℕ}

abbrev Matrix (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Assignment (m n : ℕ) := Fin m → Finset (Fin n)
def col (x : Matrix m n) (j : Fin n) := ∑ i, x i j
def feasible (b : Fin m → ℕ) (x : Matrix m n) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = (b i : ℝ)) ∧ ∀ j, col x j ≤ 1
def frac (x : Matrix m n) := univ.filter fun p : Fin m × Fin n =>
  0 < x p.1 p.2 ∧ x p.1 p.2 < 1
def law (b : Fin m → ℕ) (x : Matrix m n) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (A : Fin k → Assignment m n),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ t i, (A t i).card = b i) ∧ (∀ t i j, i ≠ j → Disjoint (A t i) (A t j)) ∧
    (∀ i j, (∑ t ∈ univ.filter (fun t => j ∈ A t i), p t) = x i j) ∧
    ∀ S : Finset (Fin n),
      let U := fun t => univ.biUnion (A t)
      (∑ t ∈ univ.filter (fun t => S ⊆ U t), p t) ≤ ∏ j ∈ S, col x j ∧
      (∑ t ∈ univ.filter (fun t => Disjoint S (U t)), p t) ≤ ∏ j ∈ S, (1-col x j)

lemma concave (x y z : Fin n → ℝ) (t : ℝ) (ht : 0 < t) (hu : t < 1)
    (hx : ∀ j, 0 ≤ x j) (he : ∀ j, x j = t * y j + (1-t)*z j)
    (hs : ∑ j, y j = ∑ j, z j)
    (hc : (univ.filter fun j => y j ≠ z j).card ≤ 2)
    (S : Finset (Fin n)) :
    t * (∏ j ∈ S, y j) + (1-t) * (∏ j ∈ S, z j) ≤ ∏ j ∈ S, x j := by
  let D := univ.filter fun j => y j ≠ z j
  let T := S ∩ D
  have hT : T ⊆ S := inter_subset_left
  have hz (j : Fin n) (hj : j ∈ S \ T) : y j = z j := by
    rcases mem_sdiff.mp hj with ⟨hj,hN⟩
    by_contra h
    exact hN (mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have a : ∏ j ∈ S \ T, y j = ∏ j ∈ S \ T, x j := by
    apply prod_congr rfl
    intro j hj
    rw [he,hz j hj]
    ring
  have b : ∏ j ∈ S \ T, z j = ∏ j ∈ S \ T, x j :=
    (prod_congr rfl (fun j hj => (hz j hj).symm)).trans a
  have hl : t * (∏ j ∈ T, y j) + (1-t) * (∏ j ∈ T, z j) ≤ ∏ j ∈ T, x j := by
    have td : T ⊆ D := inter_subset_right
    have hle : T.card ≤ 2 := (card_le_card td).trans hc
    rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with e|e|e
    · rw [card_eq_zero.mp e]
      simp
    · obtain ⟨j,hj⟩ := card_eq_one.mp e
      simp [hj,he]
    obtain ⟨i,j,hij,eq⟩ := card_eq_two.mp e
    have heq : T = D := eq_of_subset_of_card_le td (hc.trans e.ge)
    have hd : ∑ k ∈ D, (y k - z k) = 0 := by
      rw [show D = univ.filter (fun j => y j ≠ z j) from rfl,sum_filter]
      have h (k) : (if y k ≠ z k then y k-z k else 0) = y k-z k := by
        by_cases hk : y k = z k <;> simp [hk]
      simp only [h,sum_sub_distrib,hs,sub_self]
    rw [← heq,eq,sum_insert (by simp [hij]),sum_singleton] at hd
    rw [eq,prod_insert (by simp [hij]),prod_insert (by simp [hij]),
      prod_insert (by simp [hij]),prod_singleton,prod_singleton,prod_singleton,he,he]
    have hj : y j = z j - (y i-z i) := by linarith
    rw [hj]
    linarith only [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hu.le)) (sq_nonneg (y i-z i))]
  rw [← prod_sdiff (f := y) hT,← prod_sdiff (f := z) hT,← prod_sdiff (f := x) hT,a,b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (prod_nonneg fun j _ => hx j))
  exact le_of_eq (by ring)

lemma pure (b : Fin m → ℕ) (x : Matrix m n) (hx : feasible b x)
    (h : ¬(frac x).Nonempty) : law b x := by
  let A (i : Fin m) := univ.filter fun j => x i j = 1
  let U := univ.biUnion A
  have hle (i j) : x i j ≤ col x j := single_le_sum (fun k _ => hx.1 k j) (mem_univ i)
  have entry (i j) : x i j = if j ∈ A i then 1 else 0 := by
    by_cases hh : j ∈ A i
    · rw [ite_eq_left hh]
      exact (mem_filter.mp hh).2
    rw [ite_eq_right hh]
    by_contra hne
    have hlt : x i j < 1 := lt_of_le_of_ne ((hle i j).trans (hx.2.2 j))
      (fun e => hh (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact h ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hx.1 i j) (Ne.symm hne),hlt⟩⟩
  have quota (i) : (A i).card = b i := by
    have q := hx.2.1 i
    simp only [entry,Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at q
    exact_mod_cast q
  have disj (i k) (hneq : i ≠ k) : Disjoint (A i) (A k) := by
    apply disjoint_left.mpr
    intro j hij hkj
    have hs : ∑ a ∈ ({i,k} : Finset (Fin m)), x a j ≤ col x j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hx.1 l j
    rw [sum_insert (by simp [hneq]),sum_singleton,(mem_filter.mp hij).2,(mem_filter.mp hkj).2] at hs
    linarith [hx.2.2 j]
  have hc (j) : 0 ≤ col x j := sum_nonneg fun i _ => hx.1 i j
  have full (j) (hj : j ∈ U) : col x j = 1 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact le_antisymm (hx.2.2 j) ((mem_filter.mp hi).2.symm.le.trans (hle i j))
  have empty (j) (hj : j ∉ U) : col x j = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [entry,ite_eq_right (show j ∉ A i from fun he => hj (mem_biUnion.mpr ⟨i,hi,he⟩))]
  refine ⟨1,fun _ => 1,fun _ => A,fun _ => zero_le_one,by simp,
    fun _ => quota,fun _ => disj,?_,?_⟩
  · intro i j
    rw [entry]
    by_cases hj : j ∈ A i <;> simp [hj]
  intro S
  constructor
  · by_cases hs : S ⊆ U
    · have hv : ∏ j ∈ S, col x j = 1 := prod_eq_one fun j hj => full j (hs hj)
      change (∑ _t ∈ (univ : Finset (Fin 1)).filter (fun _ => S ⊆ U), (1:ℝ)) ≤ _
      simp [hs,hv]
    · change (∑ _t ∈ (univ : Finset (Fin 1)).filter (fun _ => S ⊆ U), (1:ℝ)) ≤ _
      simp [hs]
      exact prod_nonneg fun j _ => hc j
  · by_cases hs : Disjoint S U
    · have hv : ∏ j ∈ S, (1-col x j) = 1 := prod_eq_one fun j hj => by
        rw [empty j (disjoint_left.mp hs hj),sub_zero]
      change (∑ _t ∈ (univ : Finset (Fin 1)).filter (fun _ => Disjoint S U), (1:ℝ)) ≤ _
      simp [hs,hv]
    · change (∑ _t ∈ (univ : Finset (Fin 1)).filter (fun _ => Disjoint S U), (1:ℝ)) ≤ _
      simp [hs]
      exact prod_nonneg fun j _ => sub_nonneg.mpr (hx.2.2 j)

end HpzLaw
end
open Finset
noncomputable section
namespace HpzLaw
variable {m n : ℕ}

lemma append_sum {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ)
    (A : Fin k → Assignment m n) (B : Fin l → Assignment m n) (t : ℝ)
    (P : Assignment m n → Prop) [DecidablePred P] :
    (∑ i ∈ univ.filter (fun i => P (Fin.append A B i)),
      Fin.append (fun j => t * p j) (fun j => (1-t) * q j) i) =
      t * (∑ i ∈ univ.filter (fun i => P (A i)), p i) +
      (1-t) * (∑ i ∈ univ.filter (fun i => P (B i)), q i) := by
  simp only [sum_filter,Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_sum,mul_ite,mul_zero]

lemma mix (b : Fin m → ℕ) (x y z : Matrix m n) (t : ℝ)
    (hx : feasible b x) (hy : feasible b y) (hz : feasible b z)
    (ht : 0 < t) (hu : t < 1)
    (he : ∀ i j, x i j = t*y i j + (1-t)*z i j)
    (hd : (univ.filter fun j => col y j ≠ col z j).card ≤ 2)
    (Y : law b y) (Z : law b z) : law b x := by
  have hc (j) : col x j = t*col y j + (1-t)*col z j := by
    unfold col
    simp only [he,sum_add_distrib,mul_sum]
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr hu.le
  have hs : ∑ j, col y j = ∑ j, col z j := by
    unfold col
    rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun j i => z i j)]
    exact sum_congr rfl fun i _ => (hy.2.1 i).trans (hz.2.1 i).symm
  have h1 := concave (col x) (col y) (col z) t ht hu
    (fun j => sum_nonneg fun i _ => hx.1 i j) hc hs hd
  have h2 := concave (fun j => 1-col x j) (fun j => 1-col y j) (fun j => 1-col z j) t ht hu
    (fun j => sub_nonneg.mpr (hx.2.2 j)) (fun j => by rw [hc]; ring)
    (by simp only [sum_sub_distrib,hs]) (by simpa using hd)
  obtain ⟨k,p,A,hp,hps,hA,hAd,hAm,hAE⟩ := Y
  obtain ⟨l,q,B,hq,hqs,hB,hBd,hBm,hBE⟩ := Z
  refine ⟨k+l,Fin.append (fun j => t*p j) (fun j => (1-t)*q j),Fin.append A B,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact mul_nonneg ht.le (hp j)
    · rw [Fin.append_right]
      exact mul_nonneg ht' (hq j)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,← mul_sum,hps,hqs]
    ring
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hA j
    · rw [Fin.append_right]
      exact hB j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hAd j
    · rw [Fin.append_right]
      exact hBd j
  · intro i j
    rw [append_sum p q A B t (fun a => j ∈ a i),hAm,hBm,he]
  · intro S
    constructor
    · rw [append_sum p q A B t (fun a => S ⊆ univ.biUnion a)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hAE S).1 ht.le)
        (mul_le_mul_of_nonneg_left (hBE S).1 ht')).trans (h1 S)
    · rw [append_sum p q A B t (fun a => Disjoint S (univ.biUnion a))]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hAE S).2 ht.le)
        (mul_le_mul_of_nonneg_left (hBE S).2 ht')).trans (h2 S)

end HpzLaw
end
open HpzLaw
theorem hpzLaw (hsplit : (by
    classical
    exact
      ∀ (m n : ℕ) (b : Fin m → ℕ),
        let C := fun (x : Fin m → Fin n → ℝ) j => ∑ i, x i j
        let ok := fun x : Fin m → Fin n → ℝ => (∀ i j, 0 ≤ x i j) ∧
          (∀ i, ∑ j, x i j = (b i : ℝ)) ∧ ∀ j, C x j ≤ 1
        let F := fun x : Fin m → Fin n → ℝ => Finset.univ.filter fun p : Fin m × Fin n =>
          0 < x p.1 p.2 ∧ x p.1 p.2 < 1
        ∀ x, ok x → (F x).Nonempty →
          ∃ y z t, ok y ∧ ok z ∧ (0:ℝ) < t ∧ t < 1 ∧
            (∀ i j, x i j = t*y i j + (1-t)*z i j) ∧
            (F y).card < (F x).card ∧ (F z).card < (F x).card ∧
            (Finset.univ.filter fun j => C y j ≠ C z j).card ≤ 2)) :
    (by
      classical
      exact
        ∀ (m n : ℕ) (b : Fin m → ℕ) (x : Fin m → Fin n → ℝ),
          (∀ i j, 0 ≤ x i j) → (∀ i, ∑ j, x i j = (b i : ℝ)) →
          let c := fun j => ∑ i, x i j
          (∀ j, c j ≤ 1) →
          ∃ (k : ℕ) (p : Fin k → ℝ) (A : Fin k → Fin m → Finset (Fin n)),
            (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
            (∀ t i, (A t i).card = b i) ∧ (∀ t i j, i ≠ j → Disjoint (A t i) (A t j)) ∧
            (∀ i j, (∑ t ∈ Finset.univ.filter (fun t => j ∈ A t i), p t) = x i j) ∧
            ∀ S : Finset (Fin n),
              let U := fun t => Finset.univ.biUnion (A t)
              (∑ t ∈ Finset.univ.filter (fun t => S ⊆ U t), p t) ≤ ∏ j ∈ S, c j ∧
              (∑ t ∈ Finset.univ.filter (fun t => Disjoint S (U t)), p t) ≤ ∏ j ∈ S, (1-c j)) := by
  classical
  intro m n b x h0 hsum c hc
  have hx : feasible b x := ⟨h0,hsum,hc⟩
  change law b x
  clear h0 hsum hc c
  induction x using (measure (fun w : HpzLaw.Matrix m n => (HpzLaw.frac w).card)).wf.induction with
  | h x ih =>
    by_cases h : (HpzLaw.frac x).Nonempty
    · obtain ⟨y,z,t,hy,hz,ht,hu,he,ly,lz,hd⟩ := hsplit m n b x hx h
      exact mix b x y z t hx hy hz ht hu he hd (ih y ly hy) (ih z lz hz)
    · exact HpzLaw.pure b x hx h



open Finset

private theorem hpzMoment {k n : ℕ} (p : Fin k → ℝ)
    (U : Fin k → Finset (Fin n)) (c : Fin n → ℝ)
    (hmiss : ∀ S : Finset (Fin n),
      (∑ t ∈ univ.filter (fun t => Disjoint S (U t)), p t) ≤ ∏ j ∈ S, (1-c j))
    (z : ℝ) (hz : 0 < z) (hz' : z < 1) (W S : Finset (Fin n))
    (hd : Disjoint S W) :
    (∑ t ∈ univ.filter (fun t => Disjoint S (U t)), p t * z ^ (W ∩ U t).card) ≤
      (∏ j ∈ S, (1-c j)) * ∏ j ∈ W, (1-c j+z*c j) := by
  induction W using Finset.induction_on generalizing S with
  | empty => simpa using hmiss S
  | @insert a W ha ih =>
    obtain ⟨has,hd'⟩ := disjoint_insert_right.mp hd
    have e : (∑ t ∈ univ.filter (fun t => Disjoint S (U t)),
        p t * z ^ (insert a W ∩ U t).card) =
        z * (∑ t ∈ univ.filter (fun t => Disjoint S (U t)), p t * z ^ (W ∩ U t).card) +
        (1-z) * (∑ t ∈ univ.filter (fun t => Disjoint (insert a S) (U t)),
          p t * z ^ (W ∩ U t).card) := by
      rw [sum_filter, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      simp only [disjoint_insert_left]
      by_cases ht : a ∈ U t
      · have hout : a ∉ W ∩ U t := fun hm => ha (mem_inter.mp hm).1
        rw [insert_inter_of_mem ht,card_insert_of_notMem hout,pow_succ]
        by_cases hs : Disjoint S (U t) <;> simp [ht,hs]
        ring
      rw [insert_inter_of_notMem ht]
      by_cases hs : Disjoint S (U t) <;> simp [ht,hs]
      ring
    rw [e]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih S hd') hz.le)
      (mul_le_mul_of_nonneg_left (ih (insert a S) (disjoint_insert_left.mpr ⟨ha,hd'⟩))
        (sub_nonneg.mpr hz'.le))).trans ?_
    rw [prod_insert has,prod_insert ha]
    exact le_of_eq (by ring)

theorem hpzWindows (hlaw :
    ∀ (m n : ℕ) (b : Fin m → ℕ) (x : Fin m → Fin n → ℝ),
      (∀ i j, 0 ≤ x i j) → (∀ i, ∑ j, x i j = (b i : ℝ)) →
      let c := fun j => ∑ i, x i j
      (∀ j, c j ≤ 1) →
      ∃ (k : ℕ) (p : Fin k → ℝ) (A : Fin k → Fin m → Finset (Fin n)),
        (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
        (∀ t i, (A t i).card = b i) ∧ (∀ t i j, i ≠ j → Disjoint (A t i) (A t j)) ∧
        (∀ i j, (∑ t ∈ Finset.univ.filter (fun t => j ∈ A t i), p t) = x i j) ∧
        ∀ S : Finset (Fin n),
          let U := fun t => Finset.univ.biUnion (A t)
          (∑ t ∈ Finset.univ.filter (fun t => S ⊆ U t), p t) ≤ ∏ j ∈ S, c j ∧
          (∑ t ∈ Finset.univ.filter (fun t => Disjoint S (U t)), p t) ≤ ∏ j ∈ S, (1-c j)) :
    ∀ (m n l : ℕ) (b : Fin m → ℕ) (x : Fin m → Fin n → ℝ)
        (W : Fin l → Finset (Fin n)) (r : Fin l → ℕ) (z : Fin l → ℝ),
      (∀ i j, 0 ≤ x i j) → (∀ i, ∑ j, x i j = (b i : ℝ)) →
      let c := fun j => ∑ i, x i j
      (∀ j, c j ≤ 1) → (∀ h, 0 < r h ∧ 0 < z h ∧ z h < 1) →
      (∑ h, (∏ j ∈ W h, (1-c j + z h*c j)) / (z h)^(r h-1)) < 1 →
      ∃ A : Fin m → Finset (Fin n), (∀ i, (A i).card = b i) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, ∀ j ∈ A i, 0 < x i j) ∧
        ∀ h, r h ≤ (W h ∩ Finset.univ.biUnion A).card := by
  intro m n l b x W r z hx hrow c hcol hz hbudget
  obtain ⟨k,p,A,hp,hone,hcard,hdis,hmarg,hjoint⟩ := hlaw m n b x hx hrow hcol
  let U := fun t => univ.biUnion (A t)
  let cost := fun (t : Fin k) (h : Fin l) =>
    p t * z h ^ (W h ∩ U t).card / (z h)^(r h-1)
  have total : (∑ t, ∑ h, cost t h) < 1 := by
    refine lt_of_le_of_lt ?_ hbudget
    rw [sum_comm]
    apply sum_le_sum
    intro h _
    have zpos := (hz h).2.1
    dsimp only [cost]
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg zpos.le _)
    simpa using hpzMoment p U c (fun S => (hjoint S).2)
      (z h) zpos (hz h).2.2 (W h) ∅ (by simp)
  have good : ∃ t, (∑ h, cost t h) < p t := by
    by_contra! h
    have hh := sum_le_sum (s:=univ) (fun t _ => h t)
    exact total.not_ge (hone ▸ hh)
  obtain ⟨t,ht⟩ := good
  have nonneg (h : Fin l) : 0 ≤ cost t h := by
    dsimp only [cost]
    have := hp t
    have := (hz h).2.1
    positivity
  have hpt := lt_of_le_of_lt (sum_nonneg (fun h _ => nonneg h)) ht
  refine ⟨A t,hcard t,hdis t,?_,?_⟩
  · intro i j hj
    rw [←hmarg i j]
    exact hpt.trans_le (single_le_sum (f:=p) (fun a _ => hp a)
      (mem_filter.mpr ⟨mem_univ t,hj⟩))
  intro h
  change r h ≤ (W h ∩ U t).card
  by_contra! hlt
  have hterm : cost t h < p t :=
    lt_of_le_of_lt (single_le_sum (f:=cost t) (fun a _ => nonneg a) (mem_univ h)) ht
  apply hterm.not_ge
  dsimp only [cost]
  obtain ⟨_,hpz,hlz⟩ := hz h
  apply (le_div_iff₀ (pow_pos hpz _)).mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpz.le hlz.le (by omega)) hpt.le



theorem Conjectures.Goldbach.Hpz83mWindows : (
by
  classical
  exact
    ∀ (m n l : ℕ) (b : Fin m → ℕ) (x : Fin m → Fin n → ℝ)
        (W : Fin l → Finset (Fin n)) (r : Fin l → ℕ) (z : Fin l → ℝ),
      (∀ i j, 0 ≤ x i j) → (∀ i, ∑ j, x i j = (b i : ℝ)) →
      let c := fun j => ∑ i, x i j
      (∀ j, c j ≤ 1) → (∀ h, 0 < r h ∧ 0 < z h ∧ z h < 1) →
      (∑ h, (∏ j ∈ W h, (1-c j + z h*c j)) / (z h)^(r h-1)) < 1 →
      ∃ A : Fin m → Finset (Fin n), (∀ i, (A i).card = b i) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, ∀ j ∈ A i, 0 < x i j) ∧
        ∀ h, r h ≤ (W h ∩ Finset.univ.biUnion A).card
) :=
  hpzWindows (hpzLaw hpzSplit)
