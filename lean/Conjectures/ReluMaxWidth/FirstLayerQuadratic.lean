import Mathlib

-- First-layer bound of S. Lu, Sharp Closure Thresholds for Two-Hidden-Layer
-- ReLU Networks, doi:10.5281/zenodo.22728502, Theorem 2.13.
-- We count minimal centered supports instead of separating triangles and claws.
-- The ray calculation uses the same elementary identities as SecondLayerLinear.

namespace FirstWidth
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

def Pairs (M : Finset (Finset α)) := M.filter (fun B => B.card = 2)
def Large (M : Finset (Finset α)) := M.filter (fun B => 3 ≤ B.card ∧ B.card ≤ 4)
def missing (M : Finset (Finset α)) (v : α) :=
  univ.filter (fun a => a ≠ v ∧ ({v,a} : Finset α) ∉ M)
def centers (M : Finset (Finset α)) (B : Finset α) :=
  B.filter (fun v => ∀ A ∈ M, A ⊂ B → v ∉ A)
def active (M : Finset (Finset α)) (v : α) :=
  (Large M).filter (fun B => v ∈ centers M B)

-- Each minimal support with at least three vertices covers at most d - 2
-- triples among d missing neighbors of its center.
omit [Fintype α] in
private theorem multiplicity {B U : Finset α} {v : α} (hv : v ∈ B) (hb : 3 ≤ B.card) :
    ((U.powersetCard 3).filter (fun T => B ⊆ insert v T)).card ≤ U.card - 2 := by
  let D := (U.powersetCard 3).filter (fun T => B ⊆ insert v T)
  have he : 2 ≤ (B.erase v).card := by rw [card_erase_of_mem hv]; omega
  obtain ⟨A,ha,h2⟩ := exists_subset_card_eq he
  have hD (T : Finset α) (ht : T ∈ D) : T ⊆ U ∧ T.card = 3 ∧ A ⊆ T := by
    obtain ⟨ht',hbt⟩ := mem_filter.mp ht
    obtain ⟨hs,h3⟩ := mem_powersetCard.mp ht'
    refine ⟨hs,h3,?_⟩
    intro a h
    obtain ⟨hne,hb'⟩ := mem_erase.mp (ha h)
    exact (mem_insert.mp (hbt hb')).resolve_left hne
  change D.card ≤ _
  by_cases hd : D.Nonempty
  · obtain ⟨T,ht⟩ := hd
    have hau : A ⊆ U := Subset.trans (hD T ht).2.2 (hD T ht).1
    have hle : D.card ≤ ((U \ A).powersetCard 1).card := by
      apply card_le_card_of_injOn (fun S => S \ A)
      · intro S hs
        obtain ⟨hu, h3, hsub⟩ := hD S hs
        refine mem_powersetCard.mpr ⟨?_,?_⟩
        · intro a h
          exact mem_sdiff.mpr ⟨hu (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
        · rw [card_sdiff_of_subset hsub, h3, h2]
      · intro S hs T ht heq
        change S \ A = T \ A at heq
        exact (sdiff_union_of_subset (hD S hs).2.2).symm.trans
          ((congrArg (fun F => F ∪ A) heq).trans (sdiff_union_of_subset (hD T ht).2.2))
    simpa only [card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset hau,h2] using hle
  · simp [not_nonempty_iff_eq_empty.mp hd]

private theorem degree_arith (d c : ℕ) (h : d.choose 3 ≤ c * (d - 2)) :
    3 * d ≤ 2 * c + 8 := by
  by_cases hd : d ≤ 2
  · omega
  have hc : (d - 1) * d ≤ 6 * c := by
    apply Nat.le_of_mul_le_mul_right (c := d - 2) _ (by omega)
    have hh := Nat.descFactorial_eq_factorial_mul_choose d 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hh
    norm_num [Nat.factorial] at hh
    nlinarith
  have hd1 : (d - 1).succ = d := by omega
  by_cases h5 : d = 5
  · subst d
    norm_num at hc
    omega
  by_cases h4 : d ≤ 4
  · have h34 : d = 3 ∨ d = 4 := by omega
    rcases h34 with rfl|rfl <;> norm_num at hc <;> omega
  have h6 : 6 ≤ d := by omega
  have heq : (d-1) * d + d = d*d := by rw [← Nat.succ_mul, hd1]
  nlinarith

private theorem center_count (M : Finset (Finset α))
    (triple : ∀ T : Finset α, T.card = 3 → ∃ A ∈ M, 2 ≤ A.card ∧ A ⊆ T)
    (B : Finset α) (hB : B ∈ Large M) : (centers M B).card ≤ 3 := by
  have hsize := (mem_filter.mp hB).2
  have hsub : centers M B ⊆ B := filter_subset _ _
  obtain ⟨T, ht, h3⟩ := exists_subset_card_eq hsize.1
  obtain ⟨A,ha,h2,hat⟩ := triple T h3
  by_cases hb : B.card = 3
  · exact (card_le_card hsub).trans hb.le
  have hab : A ⊂ B := (Finset.ssubset_iff_subset_ne).mpr ⟨Subset.trans hat ht, fun e => by
    have hh := card_le_card hat
    rw [e] at hh
    omega⟩
  have hproper : centers M B ⊂ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
    intro he
    have hc : u ∈ centers M B := by rw [he]; exact ht (hat hu)
    exact (mem_filter.mp hc).2 A ha hab hu
  have hlt := card_lt_card hproper
  omega

private theorem find_active (M : Finset (Finset α))
    (four : ∀ (v : α) (T : Finset α), T.card = 3 → v ∉ T →
      ∃ B ∈ M, v ∈ B ∧ 2 ≤ B.card ∧ B ⊆ insert v T)
    (hmin : ∀ A ∈ M, 2 ≤ A.card)
    (v : α) (T : Finset α) (ht : T ∈ (missing M v).powersetCard 3) :
    ∃ B ∈ active M v, B ⊆ insert v T := by
  obtain ⟨hsub, h3⟩ := mem_powersetCard.mp ht
  have hvt : v ∉ T := fun h => (mem_filter.mp (hsub h)).2.1 rfl
  obtain ⟨A,hA,hva,_,has⟩ := four v T h3 hvt
  let D := M.filter (fun B => v ∈ B ∧ B ⊆ insert v T)
  have hD : D.Nonempty := ⟨A,mem_filter.mpr ⟨hA,hva,has⟩⟩
  obtain ⟨B,hb,hle⟩ := exists_min_image D Finset.card hD
  obtain ⟨hbm,hv,hbt⟩ := mem_filter.mp hb
  have hb3 : 3 ≤ B.card := by
    by_contra! he
    have h2 : B.card = 2 := by have := hmin B hbm; omega
    have her : (B.erase v).card = 1 := by rw [card_erase_of_mem hv, h2]
    obtain ⟨a, ha⟩ := card_eq_one.mp her
    have hba : B = {v,a} := by rw [← ha, insert_erase hv]
    have hav : a ≠ v := (mem_erase.mp (show a ∈ B.erase v by simp [ha])).1
    have hat : a ∈ T := (mem_insert.mp (hbt (show a ∈ B by simp [hba]))).resolve_left hav
    exact (mem_filter.mp (hsub hat)).2.2 (hba ▸ hbm)
  have hb4 : B.card ≤ 4 := by
    have := card_le_card hbt
    rw [card_insert_of_notMem hvt, h3] at this
    exact this
  refine ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨hbm,hb3,hb4⟩, mem_filter.mpr ⟨hv,?_⟩⟩,hbt⟩
  intro C hc hcb hvC
  exact (not_lt_of_ge (hle C (mem_filter.mpr ⟨hc,hvC,Subset.trans hcb.1 hbt⟩)))
    (card_lt_card hcb)

private theorem local_degree (M : Finset (Finset α))
    (four : ∀ (v : α) (T : Finset α), T.card = 3 → v ∉ T →
      ∃ B ∈ M, v ∈ B ∧ 2 ≤ B.card ∧ B ⊆ insert v T)
    (hmin : ∀ A ∈ M, 2 ≤ A.card) (v : α) :
    3 * (missing M v).card ≤ 2 * (active M v).card + 8 := by
  let U := missing M v
  let bucket := fun (B : Finset α) =>
    (U.powersetCard 3).filter (fun T => B ⊆ insert v T)
  have hcover : U.powersetCard 3 ⊆ (active M v).biUnion bucket := by
    intro T ht
    obtain ⟨B,hb,hbt⟩ := find_active M four hmin v T ht
    exact mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨ht,hbt⟩⟩
  apply degree_arith
  change U.card.choose 3 ≤ _
  rw [← card_powersetCard]
  refine (card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _B ∈ active M v, (U.card - 2) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨hL,hc⟩ := mem_filter.mp hb
      exact multiplicity (mem_filter.mp hc).1 (mem_filter.mp hL).2.1
    _ = _ := by simp [U]

private theorem degree_cover (M : Finset (Finset α)) (v : α) :
    Fintype.card α ≤ 1 + (missing M v).card + ((Pairs M).filter (fun A => v ∈ A)).card := by
  let X := (univ.erase v).filter (fun u => ({v,u} : Finset α) ∈ M)
  have hle : X.card ≤ ((Pairs M).filter (fun A => v ∈ A)).card := by
    apply card_le_card_of_injOn (fun u => ({v,u} : Finset α))
    · intro u hu
      obtain ⟨h0,h1⟩ := mem_filter.mp hu
      have hne := (mem_erase.mp h0).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h1,?_⟩,by simp⟩
      simp [hne.symm]
    · intro u hu w hw he
      have hne := (mem_erase.mp (mem_filter.mp hu).1).1
      change ({v,u} : Finset α) = {v,w} at he
      have hm : u ∈ ({v,w} : Finset α) := by rw [← he]; simp
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hc := card_filter_add_card_filter_not (s := univ.erase v)
    (fun u => ({v,u} : Finset α) ∈ M)
  have he : (univ.erase v).filter (fun u => ({v,u} : Finset α) ∉ M) = missing M v := by
    ext u
    simp [missing]
  rw [he, card_erase_of_mem (mem_univ v), card_univ] at hc
  change X.card + _ = _ at hc
  omega

private theorem incidence (D : Finset (Finset α)) (f : Finset α → Finset α) :
    (∑ v, (D.filter (fun B => v ∈ f B)).card) = ∑ B ∈ D, (f B).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← card_filter]
  congr 1
  ext x
  simp

private theorem count_rows (M : Finset (Finset α))
    (hmin : ∀ A ∈ M, 2 ≤ A.card)
    (triple : ∀ T : Finset α, T.card = 3 → ∃ A ∈ M, 2 ≤ A.card ∧ A ⊆ T)
    (four : ∀ (v : α) (T : Finset α), T.card = 3 → v ∉ T →
      ∃ B ∈ M, v ∈ B ∧ 2 ≤ B.card ∧ B ⊆ insert v T) :
    (Fintype.card α).choose 2 - 4 * Fintype.card α / 3 ≤ M.card := by
  let n := Fintype.card α
  have ha : ∑ v, (active M v).card ≤ 3 * (Large M).card := by
    unfold active
    rw [incidence (Large M) (centers M)]
    exact (sum_le_sum (center_count M triple)).trans (by simp [mul_comm])
  have hp : (∑ v, ((Pairs M).filter (fun B => v ∈ B)).card) = 2 * (Pairs M).card := by
    rw [incidence (Pairs M) (fun B => B)]
    calc
      _ = ∑ _B ∈ Pairs M, (2:ℕ) := sum_congr rfl (fun _ h => (mem_filter.mp h).2)
      _ = _ := by simp [mul_comm]
  have hdeg := sum_le_sum (s := univ) (fun v _ => degree_cover M v)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, hp, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul,mul_one] at hdeg
  have hloc := sum_le_sum (s := univ) (fun v _ => local_degree M four hmin v)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hloc
  have hdis : Disjoint (Pairs M) (Large M) := by
    apply disjoint_left.mpr
    intro B hb hc
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hc).2.1
    omega
  have hcard : (Pairs M).card + (Large M).card ≤ M.card := by
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have he : n * (n-1) ≤ n * n - n := by rw [Nat.mul_sub, Nat.mul_one]
  change n.choose 2 - 4 * n / 3 ≤ M.card
  rw [Nat.choose_two_right]
  dsimp [n] at *
  omega

end FirstWidth

namespace FirstWidth
open Finset Module
noncomputable section


variable {N p q : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ
def coord (i : Fin N) : Form N := LinearMap.proj i

def Computes (F : Vec N → ℝ) : Prop :=
  ∀ x i, (∀ l, x l ≤ x i) → F x = x i

def clip (a b : ℝ) : ℝ :=
  if 0 < a then b else if a = 0 then max 0 b else 0

def term (v a : Vec q) (G : Vec N → Vec q) (x : Vec N) :=
  ∑ j, v j * clip (a j) (G x j)

open Filter

def row (w : Vec N) : Form N := ∑ l, w l • coord l

private theorem row_apply (w x : Vec N) : row w x = ∑ i, w i * x i := by
  simp [row, LinearMap.sum_apply, coord]

def network (W : Fin p → Vec N) (a : Vec p) (U : Fin q → Vec p)
    (b v : Vec q) (c : ℝ) (x : Vec N) : ℝ :=
  (∑ j, v j * max 0 ((∑ k, U j k * max 0 (row (W k) x + a k)) + b j)) + c

def slope (W : Fin p → Vec N) (U : Fin q → Vec p) (z : Vec N) : Vec q :=
  fun j => ∑ k, U j k * max 0 (row (W k) z)

def intercept (W : Fin p → Vec N) (U : Fin q → Vec p) (z x : Vec N) : Vec q :=
  fun j => ∑ k, U j k * clip (row (W k) z) (row (W k) x)

-- A rectified affine function is eventually affine along the positive ray.
private theorem clip_event (a b : ℝ) :
    ∀ᶠ t : ℝ in atTop, max 0 (t*a + b) = t * max 0 a + clip a b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · filter_upwards [eventually_ge_atTop (-b/a)] with t ht
    have h := (div_le_iff_of_neg ha).mp ht
    rw [max_eq_left (show t*a+b ≤ 0 by linarith), max_eq_left ha.le]
    simp [clip, not_lt_of_ge ha.le, ha.ne]
  · simp [clip]
  · filter_upwards [eventually_ge_atTop (-b/a)] with t ht
    have h := (div_le_iff₀ ha).mp ht
    rw [max_eq_right (show 0 ≤ t*a+b by linarith), max_eq_right ha.le]
    simp [clip, ha]

private theorem affine_unique {a b c d : ℝ} (h : ∀ᶠ t : ℝ in atTop, t*a+b=t*c+d) :
    a=c ∧ b=d := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  have ha := ht t le_rfl
  have hb := ht (t+1) (by linarith)
  have he : a = c := by linarith
  subst c
  exact ⟨rfl, by linarith⟩

private theorem sum_clip_event {m : ℕ} (w a b : Vec m) (c : ℝ) :
    ∀ᶠ t : ℝ in atTop,
    (∑ k, w k * max 0 (t * a k + b k)) + c =
    t * (∑ k, w k * max 0 (a k)) + ((∑ k, w k * clip (a k) (b k)) + c) := by
  have hv : ∀ᶠ t : ℝ in atTop, ∀ k, max 0 (t * a k + b k) =
      t * max 0 (a k) + clip (a k) (b k) := eventually_all.mpr (fun k => clip_event _ _)
  filter_upwards [hv] with t ht
  simp only [ht, mul_add, Finset.sum_add_distrib, ← add_assoc, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun k _ => by ring)

private theorem network_event (W : Fin p → Vec N) (a : Vec p) (U : Fin q → Vec p)
    (b v : Vec q) (c : ℝ) (z x : Vec N) :
    let D := slope W U z
    let B : Vec q := fun j =>
      (∑ k, U j k * clip (row (W k) z) (row (W k) x + a k)) + b j
    ∀ᶠ t : ℝ in atTop, network W a U b v c (t • z + x) =
      t * (∑ j, v j * max 0 (D j)) + ((∑ j, v j * clip (D j) (B j)) + c) := by
  intro D B
  have hf : ∀ᶠ t : ℝ in atTop, ∀ j,
      (∑ k, U j k * max 0 (t * row (W k) z + (row (W k) x + a k))) + b j =
      t * D j + B j := by
    apply eventually_all.mpr
    intro j
    exact sum_clip_event (U j) (fun k => row (W k) z) (fun k => row (W k) x + a k) (b j)
  filter_upwards [hf, sum_clip_event v D B c] with t ht hv
  simpa only [network, map_add, map_smul, smul_eq_mul, add_assoc, ht] using hv

private theorem homogenize (W : Fin p → Vec N) (a : Vec p) (U : Fin q → Vec p)
    (b v : Vec q) (c : ℝ) (h : Computes (network W a U b v c)) :
    Computes (network W 0 U 0 v 0) := by
  intro z i hi
  have hn := network_event W a U b v c z 0
  dsimp only at hn
  let B : Vec q := fun j =>
    (∑ k, U j k * clip (row (W k) z) (row (W k) 0 + a k)) + b j
  have hv : ∀ᶠ t : ℝ in atTop, t * (∑ j, v j * max 0 (slope W U z j)) +
      ((∑ j, v j * clip (slope W U z j) (B j)) + c) = t * z i + 0 := by
    filter_upwards [hn, eventually_ge_atTop (0:ℝ)] with t ht ht0
    have ht' := h (t • z + 0) i (by
      intro k
      simp only [add_zero, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hi k) ht0)
    simpa only [add_zero, Pi.smul_apply, smul_eq_mul] using ht.symm.trans ht'
  simpa only [network, Pi.zero_apply, add_zero, slope] using (affine_unique hv).1

def factor (a : ℝ) := if 0 < a then (2:ℝ) else if a = 0 then 1 else 0

private theorem clip_same (a b : ℝ) : clip a b - clip a (-b) = factor a * b := by
  simp only [clip, factor, max_def]
  split_ifs <;> linarith


def support (w : Vec N) := univ.filter (fun i => w i ≠ 0)
def spike (i : Fin N) : Vec N := fun j => if j = i then 1 else 0

private theorem spike_eval (w : Vec N) (i : Fin N) : row w (spike i) = w i := by
  simp [row_apply, spike]

def core (W : Fin p → Vec N) : Finset (Finset (Fin N)) :=
  (univ.filter (fun k => row (W k) (fun _ => 1) = 0 ∧ W k ≠ 0)).image (fun k => support (W k))

private theorem core_size (W : Fin p → Vec N) (A : Finset (Fin N)) (hA : A ∈ core W) :
    2 ≤ A.card := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hA
  obtain ⟨hzero,hw⟩ := (mem_filter.mp hk).2
  by_contra! h
  have he : ∃ i, W k i ≠ 0 := by
    by_contra! he
    exact hw (funext he)
  obtain ⟨i,hi⟩ := he
  have h1 : (support (W k)).card ≤ 1 := by omega
  have hsum : row (W k) (fun _ => 1) = W k i := by
    simp only [row_apply, mul_one]
    apply sum_eq_single i
    · intro j _ hji
      by_contra hj
      exact hji (card_le_one.mp h1 j (mem_filter.mpr ⟨mem_univ _,hj⟩)
        i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · intro hi0
      exact (hi0 (mem_univ _)).elim
  exact hi (hsum.symm.trans hzero)

def Realizes (S : Finset (Fin N)) (F : Vec N → ℝ) :=
  ∀ x i, i ∈ S → (∀ j ∈ S, x j ≤ x i) → F x = x i

private theorem localize (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0)) (z : Vec N) (S : Finset (Fin N))
    (hz : ∀ i ∈ S, ∀ j ∈ S, z i = z j) (hl : ∀ i ∈ S, ∀ j ∉ S, z j < z i) :
    Realizes S (term v (slope W U z) (intercept W U z)) := by
  intro x i hi hmax
  have he : ∀ᶠ t : ℝ in atTop, ∀ j, (t • z + x) j ≤ (t • z + x) i := by
    apply eventually_all.mpr
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ S
    · rw [hz j hj i hi]
      exact Eventually.of_forall (fun _ => add_le_add_right (hmax j hj) _)
    · have hp := sub_pos.mpr (hl i hi j hj)
      filter_upwards [eventually_ge_atTop ((x j - x i) / (z i - z j))] with t ht
      linarith only [(div_le_iff₀ hp).mp ht]
  have hv : ∀ᶠ t : ℝ in atTop,
      t * (∑ j, v j * max 0 (slope W U z j)) + term v (slope W U z) (intercept W U z) x =
        t * z i + x i := by
    filter_upwards [network_event W 0 U 0 v 0 z x, he] with t hn ht
    simpa only [term, intercept, Pi.zero_apply, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hn.symm.trans (h _ i ht)
  exact (affine_unique hv).2

-- Expose precisely the tied coordinates, avoiding accidental zero slopes.
private theorem expose (W : Fin p → Vec N) (S : Finset (Fin N)) :
    ∃ z : Vec N, (∀ i ∈ S, ∀ j ∈ S, z i = z j) ∧
      (∀ i ∈ S, ∀ j ∉ S, z j < z i) ∧
      ∀ k, row (W k) z = 0 → W k ≠ 0 →
        support (W k) ∈ core W ∧ support (W k) ⊆ S := by
  classical
  let V : Submodule ℝ (Vec N) :=
    ⨅ i : S, ⨅ j : S, LinearMap.ker (coord i.val - coord j.val)
  have viff (x : Vec N) : x ∈ V ↔ ∀ i ∈ S, ∀ j ∈ S, x i = x j := by
    simp only [V, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      sub_eq_zero, coord, LinearMap.proj_apply, Subtype.forall]
  let I := {k : Fin p // ∃ y ∈ V, row (W k) y ≠ 0}
  obtain ⟨u, hu, hg⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V
    (fun k : I => row (W k.val)) (fun k => k.property)
  let e : Vec N := fun i => if i ∈ S then 0 else -1
  have hneq : ∀ᶠ t : ℝ in atTop, ∀ k : I, row (W k.val) (t • e + u) ≠ 0 := by
    apply eventually_all.mpr
    intro k
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hk : row (W k.val) e = 0
    · simp [hk, hg k]
    · filter_upwards [eventually_gt_atTop (-row (W k.val) u / row (W k.val) e)] with t ht
      exact fun h => ht.ne' ((eq_div_iff hk).mpr (by linarith))
  have hlt : ∀ᶠ t : ℝ in atTop, ∀ i j, u j - u i < t := by
    apply eventually_all.mpr
    intro i
    exact eventually_all.mpr (fun j => eventually_gt_atTop _)
  obtain ⟨t, ht, hlarge⟩ := (hneq.and hlt).exists
  refine ⟨t • e + u,?_,?_,?_⟩
  · intro i hi j hj
    simp [e, hi, hj, show u i = u j from (viff u).mp hu i hi j hj]
  · intro i hi j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,e, ite_eq_left hi, ite_eq_right hj]
    linarith only [hlarge i j]
  · intro k hk h0
    have hkill : ∀ y ∈ V, row (W k) y = 0 := by
      intro y hy
      by_contra h
      exact ht ⟨k,y,hy,h⟩ hk
    refine ⟨mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hkill _ ((viff _).mpr (fun _ _ _ _ => rfl)),h0⟩,rfl⟩,?_⟩
    intro i hi
    by_contra hn
    have hs : spike i ∈ V := by
      apply (viff _).mpr
      intro j hj l hl
      have hji : j ≠ i := fun hh => hn (hh ▸ hj)
      have hli : l ≠ i := fun hh => hn (hh ▸ hl)
      simp [spike,hji,hli]
    exact (mem_filter.mp hi).2 ((spike_eval _ _).symm.trans (hkill _ hs))

-- The odd part of a one-hidden-layer function is linear. The maximum of
-- three independent coordinates violates additivity on two unit vectors.
def LinearOdd (F : Vec N → ℝ) := ∃ L : Form N, ∀ x, F x - F (-x) = L x

private theorem oddMix (w : Vec q) (f : Vec N → Vec q)
    (hf : ∀ j, LinearOdd (fun x => f x j)) :
    LinearOdd (fun x => ∑ j, w j * f x j) := by
  choose L hL using hf
  refine ⟨∑ j, w j • L j, ?_⟩
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ← sum_sub_distrib]
  exact sum_congr rfl (fun j _ => by rw [← mul_sub,hL])

private theorem oddClip (a : ℝ) (L : Form N) :
    LinearOdd (fun x => clip a (L x)) := by
  refine ⟨factor a • L, fun x => ?_⟩
  simp only [map_neg, LinearMap.smul_apply, smul_eq_mul, clip_same]

private theorem notOdd (S : Finset (Fin N)) (h3 : S.card = 3) (F : Vec N → ℝ)
    (hr : Realizes S F) (ho : LinearOdd F) : False := by
  obtain ⟨L,hL⟩ := ho
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h3
  have ha := hr (spike i) i (by simp) (by simp [spike,hij.symm,hik.symm])
  have hb := hr (spike j) j (by simp) (by simp [spike,hij,hjk.symm])
  have hc := hr (spike i + spike j) i (by simp)
    (by simp [spike,hij,hij.symm,hik.symm,hjk.symm])
  have hd := hr (-spike i) k (by simp) (by simp [spike,hij.symm,hik.symm])
  have he := hr (-spike j) k (by simp) (by simp [spike,hij,hjk.symm])
  have hf := hr (-(spike i + spike j)) k (by simp)
    (by simp [spike,hij,hij.symm,hik.symm,hjk.symm])
  have hx := hL (spike i)
  have hy := hL (spike j)
  have hz := hL (spike i + spike j)
  rw [ha,hd] at hx
  rw [hb,he] at hy
  rw [hc,hf,map_add] at hz
  simp only [Pi.add_apply, Pi.neg_apply, spike, ite_true,
    ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_eq_right hij] at hx hy hz
  linarith

private theorem triple_core (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0)) (S : Finset (Fin N)) (h3 : S.card = 3) :
    ∃ A ∈ core W, 2 ≤ A.card ∧ A ⊆ S := by
  obtain ⟨z,hz,hl,hk⟩ := expose W S
  have hr := localize W U v h z S hz hl
  by_contra hbad
  let L : Fin p → Form N := fun k => if 0 < row (W k) z then row (W k) else 0
  have he (k : Fin p) (x : Vec N) :
      clip (row (W k) z) (row (W k) x) = L k x := by
    by_cases hzero : row (W k) z = 0
    · have hw : W k = 0 := by
        by_contra hw'
        obtain ⟨hm,hs⟩ := hk k hzero hw'
        exact hbad ⟨_,hm,core_size W _ hm,hs⟩
      simp [L,clip,hw,row_apply]
    by_cases hp : 0 < row (W k) z <;> simp [L,clip,hzero,hp]
  apply notOdd S h3 _ hr
  apply oddMix v (fun x j => clip (slope W U z j) (intercept W U z x j))
  intro j
  let A : Form N := ∑ k, U j k • L k
  have hA (x : Vec N) : intercept W U z x j = A x := by
    simp only [A, intercept, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he]
  simp only [hA]
  exact oddClip _ _

-- With no nonlinear dependence on the distinguished coordinate, comparing
-- the two ends of that line reduces the other three coordinates to one layer.
def jump (a b : ℝ) :=
  if a = 0 then (if 0 < b then (1 : ℝ) else if b < 0 then -1 else 0) else 0

private theorem compare_event (a b y : ℝ) :
    ∀ᶠ t : ℝ in atTop, clip a (t*b + y) - clip a ((-t)*b + y) =
      t * (factor a * b) + jump a b * y := by
  by_cases ha : a = 0
  · subst a
    filter_upwards [clip_event b y, clip_event (-b) y] with t hp hm
    rw [show -t * b = t * (-b) by ring]
    simp only [clip, lt_self_iff_false, ↓reduceIte, hp, hm, factor, jump]
    rcases lt_trichotomy b 0 with hb|rfl|hb
    · simp [hb,not_lt_of_ge hb.le,hb.ne,neg_pos.mpr hb,max_eq_left hb.le,
        max_eq_right (neg_nonneg.mpr hb.le)]
      ring
    · simp
    · simp [hb,hb.ne',not_lt_of_ge (neg_nonpos.mpr hb.le),
        max_eq_right hb.le,max_eq_left (neg_nonpos.mpr hb.le)]
  · apply Eventually.of_forall
    intro t
    by_cases h : 0 < a <;> simp [clip,factor,jump,ha,h]
    ring

private theorem move_intercept (W : Fin p → Vec N) (U : Fin q → Vec p)
    (z : Vec N) (i : Fin N) (h : ∀ k, row (W k) z = 0 → W k i = 0)
    (x : Vec N) (t : ℝ) (j : Fin q) :
    intercept W U z (t • spike i + x) j =
    t * intercept W U z (spike i) j + intercept W U z x j := by
  simp only [intercept, map_add, map_smul, smul_eq_mul, spike_eval, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : row (W k) z = 0
  · simp [clip, hk, h k hk]
  by_cases hp : 0 < row (W k) z <;> simp [clip,hk,hp]
  ring

private theorem compare_line (a v : Vec q) (G : Vec N → Vec q) (i : Fin N)
    (h : ∀ x : Vec N, ∀ t : ℝ, ∀ j, G (t • spike i + x) j = t * G (spike i) j + G x j)
    (x : Vec N) :
    ∀ᶠ t : ℝ in atTop, term v a G (t • spike i + x) - term v a G ((-t) • spike i + x) =
      t * (∑ j, v j * (factor (a j) * G (spike i) j)) +
      ∑ j, (v j * jump (a j) (G (spike i) j)) * G x j := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ j,
      clip (a j) (t * G (spike i) j + G x j) - clip (a j) ((-t)*G (spike i) j + G x j) =
        t * (factor (a j) * G (spike i) j) + jump (a j) (G (spike i) j) * G x j :=
    eventually_all.mpr (fun j => compare_event _ _ _)
  filter_upwards [he] with t ht
  simp only [term, h, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub, ht]
  ring

private theorem drop_center (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T)
    (a v : Vec q) (G : Vec N → Vec q)
    (hr : Realizes (insert i T) (term v a G))
    (h : ∀ x : Vec N, ∀ t : ℝ, ∀ j, G (t • spike i + x) j = t * G (spike i) j + G x j) :
    Realizes T (fun x => x i - ∑ j, (v j * jump (a j) (G (spike i) j)) * G x j) := by
  intro x k hk hkmax
  have hki : k ≠ i := fun hh => hi (hh ▸ hk)
  have hev : ∀ᶠ t : ℝ in atTop,
      t * (∑ j, v j * (factor (a j) * G (spike i) j)) +
        (∑ j, (v j * jump (a j) (G (spike i) j)) * G x j) =
      t * 1 + (x i - x k) := by
    filter_upwards [compare_line a v G i h x, eventually_ge_atTop (x k - x i),
      eventually_ge_atTop (x i - x k)] with t ht hp hm
    have hp' : term v a G (t • spike i + x) = t + x i := by
      rw [hr _ i (mem_insert_self ..) ?_]
      · simp [spike]
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact le_rfl
      have hli : l ≠ i := fun hh => hi (hh ▸ hl)
      simp [spike,hli]
      linarith only [hp,hkmax l hl]
    have hm' : term v a G ((-t) • spike i + x) = x k := by
      rw [hr _ k (mem_insert_of_mem hk) ?_]
      · simp [spike,hki]
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · simp [spike,hki]
        linarith only [hm]
      have hli : l ≠ i := fun hh => hi (hh ▸ hl)
      simpa [spike,hli,hki] using hkmax l hl
    rw [← ht,hp',hm']
    ring
  dsimp only
  rw [(affine_unique hev).2]
  ring

private theorem four_core (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0))
    (i : Fin N) (T : Finset (Fin N)) (h3 : T.card = 3) (hi : i ∉ T) :
    ∃ B ∈ core W, i ∈ B ∧ 2 ≤ B.card ∧ B ⊆ insert i T := by
  obtain ⟨z,hz,hl,hk⟩ := expose W (insert i T)
  have hr := localize W U v h z (insert i T) hz hl
  by_contra hbad
  have hi0 (k : Fin p) (h0 : row (W k) z = 0) : W k i = 0 := by
    by_contra hne
    have hw : W k ≠ 0 := fun hh => hne (by rw [hh]; rfl)
    obtain ⟨hm,hs⟩ := hk k h0 hw
    exact hbad ⟨_,hm,mem_filter.mpr ⟨mem_univ _,hne⟩,core_size W _ hm,hs⟩
  have hreal := drop_center T i hi _ _ _ hr (move_intercept W U z i hi0)
  let w : Vec q := fun j => v j * jump (slope W U z j) (intercept W U z (spike i) j)
  have hodd (j : Fin q) : LinearOdd (fun x => intercept W U z x j) :=
    oddMix (U j) (fun x k => clip (row (W k) z) (row (W k) x)) (fun k => oddClip _ _)
  obtain ⟨L,hL⟩ := oddMix w (intercept W U z) hodd
  apply notOdd T h3 _ hreal
  refine ⟨(2:ℝ) • coord i - L,?_⟩
  intro x
  change (x i - ∑ j, w j * intercept W U z x j) -
    ((-x) i - ∑ j, w j * intercept W U z (-x) j) = (2:ℝ) * x i - L x
  rw [← hL]
  simp only [Pi.neg_apply]
  ring

end

end FirstWidth

open FirstWidth in
theorem Conjectures.ReluMaxWidth.FirstLayerQuadratic : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    ∀ N p q : ℕ, 4 ≤ N → Rep N p q → N.choose 2 - 4 * N / 3 ≤ p) := by
  dsimp only
  intro N p q _hN
  rintro ⟨W, a, U, b, v, c, h⟩
  have hnet : Computes (network W a U b v c) := by
    intro x i hi
    obtain ⟨j,hj,he⟩ := h x
    have heq := le_antisymm (hi j) (hj i)
    simpa only [network, row_apply, heq] using he
  have hhom := homogenize W a U b v c hnet
  have hcount := count_rows (core W) (core_size W) (triple_core W U v hhom) (four_core W U v hhom)
  rw [Fintype.card_fin] at hcount
  have hcard : (core W).card ≤ p := by
    unfold core
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (by simp))
  exact hcount.trans hcard
