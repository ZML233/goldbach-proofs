import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Indexed
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

variable {p n m : ℕ} [Fact p.Prime] {f : V p n → ℂ} {d a b q : ℝ}

omit [Fact p.Prime] in
theorem budget_lems {m : ℕ} {H q : ℝ}
    (hm : 1 ≤ m) (hH : 0 < H)
    (ha : 1 ≤ a) (hq : 0 ≤ q)
    (hl : 1 ≤ Real.log p)
    (ht : Real.log p * q ≤ a) :
    cut m p H q + 2*m*a ≤ budget m p H a q ∧
    30*m*q ≤ budget m p H a q ∧
    6*m*a ≤ budget m p H a q := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let j := 45*a + Real.log p * (1+q)
  have hj : 45*a ≤ j := by
    unfold j
    linarith [mul_nonneg
      (show 0 ≤ Real.log p by linarith) hq]
  have hqa : q ≤ a := by nlinarith
  have hma : a ≤ m*a :=
    le_mul_of_one_le_left (by linarith) hm'
  have hmj : 45*(m:ℝ)*a ≤ m*j := by
    linarith only [
      mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg m)]
  have hx :
      2 + (12*(m : ℝ)+1)*q +
        Real.log p*(1+5*q) ≤ m*j := by
    unfold j
    linarith only [
      mul_le_mul_of_nonneg_left hqa (Nat.cast_nonneg m),
      ht, hqa, ha, hma,
      mul_le_mul_of_nonneg_right hm'
        (show 0 ≤ Real.log p by linarith),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (mul_nonneg
          (show 0 ≤ Real.log p by linarith) hq)]
  have eq : budget m p H a q = m*j + H*(m*j) := by
    unfold budget bill scale j
    ring
  rw [eq]
  unfold cut
  have hn : 0 ≤ H*(m*j) :=
    mul_nonneg hH.le (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith only [
      mul_le_mul_of_nonneg_left hx hH.le,
      hn, hmj, hqa, ha, hma,
      mul_le_mul_of_nonneg_left hqa (Nat.cast_nonneg m)]

namespace BuildProof

private lemma base_pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma base_one (p : ℕ) [Fact p.Prime] : 1 ≤ (p : ℝ) :=
  by exact_mod_cast (Fact.out : p.Prime).one_lt.le

private lemma space_card (p n : ℕ) [Fact p.Prime] :
    (Fintype.card (V p n) : ℝ) = (p : ℝ) ^ n := by
  simp [V, QuadLift.VSpace, ZMod.card]

-- Convert the packet scales using the exact logarithmic base change.
private lemma scales (hp : 5 ≤ p) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    1 ≤ Real.log p ∧ 1 ≤ cost Q₀ δ ∧ 0 ≤ bits p δ ∧
    Real.log p * bits p δ ≤ cost Q₀ δ / 2 ∧
    (p : ℝ) ^ bits p δ = ((δ / 2)⁻¹) ^ 20000 := by
  have hp0 := base_pos p
  have hl : 1 ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ p by exact_mod_cast (show 2 ^ 2 ≤ p by omega))
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hl0 : 0 < Real.log p := by linarith
  have he : 1 / 2 ≤ ell δ := by
    unfold ell
    linarith [Real.log_two_gt_d9, Real.log_nonneg ((one_le_div hd).mpr hd')]
  have heq : Real.log ((δ / 2)⁻¹) = ell δ := by
    unfold ell
    rw [Real.log_inv, Real.log_div hd.ne' (by norm_num), one_div, Real.log_inv]
    ring
  have ht : bits p δ * Real.log p = 20000 * ell δ :=
    div_mul_cancel₀ _ hl0.ne'
  refine ⟨hl, ?_, div_nonneg (by linarith) hl0.le, ?_, ?_⟩
  · unfold cost Q₀
    linarith
  · rw [mul_comm, ht]
    unfold cost Q₀
    linarith
  · apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, heq, Real.log_rpow hp0, ht]
    push_cast
    rfl

private lemma scale_small (P : Packet f d a) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hq : 0 ≤ q) (heq : (p : ℝ) ^ q = d⁻¹ ^ 20000)
    {h : V p n} (hh : h ∈ P.H) : Small (P.T h) q := by
  have ht : 2 ≤ d⁻¹ := (le_inv_comm₀ (by norm_num) hd).mpr (by linarith)
  have hu : 1 ≤ d⁻¹ := by linarith
  refine ⟨hq, ?_, ?_, (P.size h hh).2, ?_⟩
  · rw [heq]
    exact ht.trans (le_self_pow₀ hu (by decide))
  · refine le_trans ?_ (P.size h hh).1
    rw [Real.rpow_neg (base_pos p).le, heq, ← inv_pow, inv_inv]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hd.le (by linarith) (by decide)) (by positivity)
  · refine (P.small h hh).trans ?_
    rw [heq, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) (by positivity)

private lemma row_mass (P : Packet f d a) (hab : a ≤ b) :
    (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ P.H.card := by
  have hp0 := base_pos p
  have hN : 0 < (p : ℝ) ^ n := by positivity
  apply le_of_mul_le_mul_right _ hN
  rw [mul_assoc, ← sq]
  have hpw := Real.rpow_le_rpow_of_exponent_le (base_one p) (neg_le_neg hab)
  refine le_trans (mul_le_mul_of_nonneg_right
    (hpw.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)))
    (sq_nonneg _)) ?_
  refine P.edges.trans ((sum_le_sum fun x _ =>
    (Nat.cast_le (α := ℝ)).mpr (card_le_card (P.valid x))).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, space_card, mul_comm]

-- The affine slice of a row collapses to one point under this map.
private def theta (M : Mat p n) : Pt p n →+ V p n :=
  AddMonoidHom.snd _ _ - M.toAddMonoidHom.comp (AddMonoidHom.fst _ _)

private lemma offset_projection (P : Packet f d a) {h : V p n} (hh : h ∈ P.H)
    (hs : Small (P.T h) q) (hq : q ≤ a / 2) :
    (((P.T h).image (theta (P.M h))).card : ℝ) ≤ (p : ℝ) ^ a := by
  let D := (P.T h).filter fun z => z.2 = P.M h z.1 + P.b h
  let π := theta (P.M h)
  have hD : D ⊆ P.T h := filter_subset _ _
  have hπ : D.image π ⊆ {P.b h} := by
    intro ξ hξ
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hξ
    apply mem_singleton.mpr
    change z.2 - P.M h z.1 = P.b h
    rw [(mem_filter.mp hz).2, add_sub_cancel_left]
  have hproj : (((P.T h).image π).card : ℝ) * D.card ≤ ((P.T h + P.T h).card : ℝ) := by
    have hr := Conjectures.BenGreen.U4Cubic.MiddleFive.projection_bound π hD
    have hm := hr.trans (Nat.mul_le_mul_left _ (card_le_card hπ))
    rw [card_singleton, mul_one] at hm
    exact_mod_cast hm
  have hp0 := base_pos p
  have hk := Real.rpow_le_rpow_of_exponent_le (base_one p) hq
  apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n by positivity)
  refine (mul_le_mul_of_nonneg_left (P.hit h hh) (Nat.cast_nonneg _)).trans
    (hproj.trans (hs.2.2.2.2.trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_)))
  rw [← mul_assoc, ← Real.rpow_add hp0, show a + -a / 2 = a / 2 by ring]

private def offsets (m : ℕ) (T : Finset (Pt p n)) (M : Mat p n) :=
  m • T.image (theta M) - m • T.image (theta M)

private lemma offset_card {T : Finset (Pt p n)} {M : Mat p n}
    (ht : ((T.image (theta M)).card : ℝ) ≤ (p : ℝ) ^ a) :
    ((offsets m T M).card : ℝ) ≤ (p : ℝ) ^ (2 * m * a) := by
  have hp0 := base_pos p
  have hc : ((m • T.image (theta M)).card : ℝ) ≤ (p : ℝ) ^ (a * m) := by
    rw [Real.rpow_mul_natCast hp0.le]
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) ht m)
    exact_mod_cast (Finset.card_nsmul_le (s := T.image (theta M)) (n := m))
  rw [show 2 * (m : ℝ) * a = a * m + a * m by ring, Real.rpow_add hp0]
  refine le_trans ?_ (mul_le_mul hc hc (by positivity) (by positivity))
  unfold offsets
  exact_mod_cast (Finset.card_sub_le (s := m • T.image (theta M)) (t := m • T.image (theta M)))

private lemma offset_mem {T D : Finset (Pt p n)} (hDT : D ⊆ T) (M : Mat p n)
    {z : Pt p n} (hz : z ∈ m • D - m • D) :
    theta M z ∈ offsets m T M := by
  have hsub : m • D ⊆ m • T := nsmul_subset_nsmul_left hDT
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hz
  unfold offsets
  rw [map_sub, ← image_nsmul]
  exact sub_mem_sub (mem_image_of_mem _ (hsub hu)) (mem_image_of_mem _ (hsub hv))

private def first (U : Submodule (ZMod p) (Pt p n)) :=
  (LinearMap.fst (ZMod p) (V p n) (V p n)).comp U.subtype

private def projected (U : Submodule (ZMod p) (Pt p n)) :=
  LinearMap.range (first U)

-- Recording the offset along with the first coordinate recovers the lifted point.
private lemma projection_card (U : Submodule (ZMod p) (Pt p n))
    (M : Mat p n) (E : Finset (V p n)) (hE : ∀ z ∈ U, theta M z ∈ E) :
    (Fintype.card U : ℝ) ≤
      (Fintype.card (projected U) : ℝ) * E.card := by
  let g : U → projected U × E :=
    fun z => ((first U).rangeRestrict z, ⟨theta M z.val, hE z.val z.property⟩)
  have hg : Function.Injective g := by
    intro z w h
    have h1 : z.val.1 = w.val.1 := congrArg (fun v => v.1.val) h
    have h2 : z.val.2 - M z.val.1 = w.val.2 - M w.val.1 := congrArg (fun v => v.2.val) h
    rw [h1] at h2
    refine Subtype.ext (Prod.ext h1 ?_)
    simpa only [sub_add_cancel] using congrArg (· + M w.val.1) h2
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_coe] at hc
  exact_mod_cast hc

private lemma project_subspace (U : Submodule (ZMod p) (Pt p n))
    (M : Mat p n) (E : Finset (V p n)) (hE : ∀ z ∈ U, theta M z ∈ E)
    {γ t : ℝ} (hu : (p : ℝ) ^ (-γ) * (p : ℝ) ^ n ≤ Fintype.card U)
    (hc : (E.card : ℝ) ≤ (p : ℝ) ^ t) (hb : γ + t ≤ b) :
    (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ Fintype.card (projected U) := by
  have hp0 := base_pos p
  apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) ^ t by positivity)
  rw [mul_right_comm, ← Real.rpow_add hp0]
  refine le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (base_one p) (show -b + t ≤ -γ by linarith))
    (by positivity)) (hu.trans ?_)
  exact (projection_card U M E hE).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))

private lemma linear_section (U : Submodule (ZMod p) (Pt p n)) :
    ∃ L : Mat p n, ∀ x ∈ projected U, (x, L x) ∈ U := by
  let π := first U
  obtain ⟨g, hg⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  obtain ⟨F, hF⟩ := g.exists_extend
  refine ⟨(LinearMap.snd (ZMod p) (V p n) (V p n)).comp (U.subtype.comp F), ?_⟩
  intro x hx
  let y : LinearMap.range π := ⟨x, hx⟩
  have h1 : π (F x) = x := by
    have he : F x = g y := LinearMap.congr_fun hF y
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hg y)
  have he : (F x).val = (x, (F x).val.2) := Prod.ext h1 rfl
  exact he ▸ (F x).property

-- Each letter consists of a position and a column index. Only the values
-- read from the letters need an additive structure.
abbrev Label (p n J : ℕ) := V p n × Fin J
abbrev LabelWord (p n J m : ℕ) := Word m (Label p n J)

variable {J : ℕ}

private def mapTri {α β : Type} (g : α → β) (t : Tri α) : Tri β :=
  (g t.1, g t.2.1, g t.2.2)

private def mapWord {α β : Type} (g : α → β) (w : Word m α) : Word m β :=
  fun j => (mapTri g (w j).1, mapTri g (w j).2)

private lemma total_hom {G K : Type} [AddCommGroup G] [AddCommGroup K]
    (g : G →+ K) (w : Word m G) : g (total w) = total (mapWord g w) := by
  simp only [total, map_sum, map_sub, tri, map_add, mapWord, mapTri]

private def position (i : LabelWord p n J m) :=
  total (mapWord Prod.fst i)

set_option synthInstance.maxSize 2048 in
private def menu (J m : ℕ) (x : V p n) : Finset (LabelWord p n J m) :=
  univ.filter fun i => position i = x

-- Translate only the first positive position in block k.
private def shift (k : Fin m) (y : V p n) (i : LabelWord p n J m) : LabelWord p n J m :=
  fun j =>
    let u := (i j).1.1
    ((((if j = k then y else 0) + u.1, u.2), (i j).1.2), (i j).2)

private lemma unshift (k : Fin m) (y : V p n) (i : LabelWord p n J m) :
    shift k (-y) (shift k y i) = i := by
  funext j
  by_cases hj : j = k <;> simp [shift, hj]

private lemma shift_position (k : Fin m) (y : V p n) (i : LabelWord p n J m) :
    position (shift k y i) = y + position i := by
  have hy : (∑ j : Fin m, if j = k then y else 0) = y := by simp
  unfold position total
  conv_rhs => lhs; rw [← hy]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [shift, tri, mapWord, mapTri]
  abel

-- For a fixed total x the new total recovers the translation. Hence
-- the menu times the whole position space embeds into all labelled words.
set_option synthInstance.maxSize 2048 in
private lemma menu_product (hm : 1 ≤ m) (x : V p n) (J : ℕ) :
    (menu J m x).card * Fintype.card (V p n) ≤ (Fintype.card (V p n) * J) ^ (6 * m) := by
  let k : Fin m := ⟨0, hm⟩
  let enc : menu J m x × V p n → LabelWord p n J m := fun u => shift k u.2 u.1.val
  have hi : Function.Injective enc := by
    rintro ⟨i, y⟩ ⟨j, z⟩ he
    change shift k y i.val = shift k z j.val at he
    have h := congrArg position he
    rw [shift_position, shift_position, (mem_filter.mp i.property).2,
      (mem_filter.mp j.property).2] at h
    obtain rfl := add_right_cancel h
    have hij := congrArg (shift k (-y)) he
    rw [unshift, unshift] at hij
    exact Prod.ext (Subtype.ext hij) rfl
  have hc := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod, Fintype.card_coe] at hc
  refine hc.trans_eq ?_
  simp only [LabelWord, Word, Tri, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [pow_mul]
  congr 1
  ring

private def wordScale (p n m : ℕ) : ℝ := ((p : ℝ) ^ n) ^ (6 * m) / (p : ℝ) ^ n

private lemma wordScale_pos (p n m : ℕ) [Fact p.Prime] : 0 < wordScale p n m := by
  have hp0 := base_pos p
  unfold wordScale
  positivity

private lemma label_menu_card (hm : 1 ≤ m) (P : Packet f d a) (hb : 6 * m * a ≤ b)
    (x : V p n) :
    ((menu P.J m x).card : ℝ) ≤ (p : ℝ) ^ b * wordScale p n m := by
  have hp0 := base_pos p
  have hc := (Nat.cast_le (α := ℝ)).mpr (menu_product hm x P.J)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, space_card, mul_pow] at hc
  have hj : (P.J : ℝ) ^ (6 * m) ≤ (p : ℝ) ^ b := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) P.count (6 * m)).trans ?_
    rw [← Real.rpow_mul_natCast hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le (base_one p)
    push_cast
    linarith
  unfold wordScale
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact hc.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hj (by positivity))

private def wordMatrix (P : Packet f d a) (i : LabelWord p n P.J m) : Mat p n :=
  total (mapWord (fun u => P.Q u.1 u.2) i)

private def wordConst (P : Packet f d a) (i : LabelWord p n P.J m) : V p n :=
  total (mapWord (fun u => P.q u.1 u.2) i)

private def decode (P : Packet f d a) (h : V p n) (u : Label p n P.J) : Pt p n :=
  (u.1, P.Q u.1 u.2 h + P.q u.1 u.2)

private lemma total_add {G : Type} [AddCommGroup G] (v w : Word m G) :
    total (v + w) = total v + total w := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [tri, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  abel

private lemma label_eval (P : Packet f d a) (h : V p n) (i : LabelWord p n P.J m) :
    total (mapWord (decode P h) i) = (position i, wordMatrix P i h + wordConst P i) := by
  apply Prod.ext
  · exact total_hom (AddMonoidHom.fst (V p n) (V p n)) (mapWord (decode P h) i)
  · let ev : Mat p n →+ V p n :=
      { toFun := fun M => M h
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let A := mapWord (fun u : Label p n P.J => P.Q u.1 u.2) i
    let c := mapWord (fun u : Label p n P.J => P.q u.1 u.2) i
    refine (total_hom (AddMonoidHom.snd (V p n) (V p n)) (mapWord (decode P h) i)).trans ?_
    change total (mapWord ev A + c) = ev (total A) + total c
    rw [total_add, total_hom]

private lemma column_label (P : Packet f d a) (hd : 0 < d) (hd' : d ≤ 1)
    {h : V p n} (hh : h ∈ P.H) :
    ∃ e : Pt p n → Label p n P.J, ∀ z ∈ P.T h, decode P h (e z) = z := by
  have he : ∀ z ∈ P.T h, ∃ u : Label p n P.J, decode P h u = z := by
    rintro ⟨x, ξ⟩ hz
    obtain ⟨hx, hw⟩ := P.peak h hh (x, ξ) hz
    change d ^ 10 ≤ ‖wigner (centeredDeriv f h) x ξ‖ at hw
    rw [wigner_centeredDeriv_eq_wigner_midProd] at hw
    have hpow : d ^ 1800 ≤ d ^ 10 := pow_le_pow_of_le_one hd.le hd' (by decide)
    obtain ⟨j, hj⟩ := P.cover h hh x hx ξ (hpow.trans hw)
    exact ⟨(x, j), Prod.ext rfl hj.symm⟩
  have : Nonempty (Label p n P.J) := ⟨(0, P.j 0)⟩
  choose! e he' using he
  exact ⟨e, he'⟩

-- Decoding at the fixed row is a left inverse on every admitted peak word.
private lemma decode_word {G K : Type} [AddCommGroup G] [Fintype G]
    {T : Finset G} {z : G} {e : G → K} {g : K → G}
    (he : ∀ u ∈ T, g (e u) = u) {w : Word m G} (hw : w ∈ words m T z) :
    mapWord g (mapWord e w) = w := by
  have ht (t : Tri G) (h : within T t) : mapTri g (mapTri e t) = t :=
    Prod.ext (he _ h.1) (Prod.ext (he _ h.2.1) (he _ h.2.2))
  funext j
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hw).2.2 j
  exact Prod.ext (ht _ h₁) (ht _ h₂)

private lemma words_total {G : Type} [AddCommGroup G] [Fintype G]
    {T : Finset G} {z : G} {w : Word m G} (hw : w ∈ words m T z) : total w = z :=
  (mem_filter.mp hw).2.1

private def probes (P : Packet f d a) (m : ℕ) (h : V p n)
    (W : Submodule (ZMod p) (V p n)) (L : Mat p n) (x : V p n) :=
  (menu P.J m x).filter fun i => x ∈ W ∧ wordMatrix P i h + wordConst P i = L x

set_option synthInstance.maxSize 2048 in
private lemma many_labels (P : Packet f d a) (hd : 0 < d) (hd' : d ≤ 1)
    {h : V p n} (hh : h ∈ P.H) (W : Submodule (ZMod p) (V p n)) (L : Mat p n)
    {x : V p n} (hx : x ∈ W) :
    (words m (P.T h) (x, L x)).card ≤ (probes P m h W L x).card := by
  obtain ⟨e, he⟩ := column_label P hd hd' hh
  refine card_le_card_of_injOn (mapWord e) ?_ ?_
  · intro w hw
    have hh' := label_eval P h (mapWord e w)
    rw [decode_word he hw, words_total hw] at hh'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hh'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1.symm⟩, hx, h2.symm⟩
  · intro w hw w' hw' hww
    have heq := congrArg (mapWord (decode P h)) hww
    rwa [decode_word he hw, decode_word he hw'] at heq

-- Project a modeled row and keep the representations of its linear section.
private lemma construct_row (pop : Popular) (model : Model)
    {H : ℝ} (hm : 1 ≤ m) (hH : 0 < H) (hyp : Prem m H) (hp : 5 ≤ p)
    (P : Packet f d a) (hd : 0 < d) (hd' : d ≤ 1)
    {h : V p n} (hh : h ∈ P.H) (hs : Small (P.T h) q) (hqa : q ≤ a / 2)
    (hcut : cut m p H q + 2 * m * a ≤ b) (hpop : 30 * m * q ≤ b)
    (hoff : 2 * m * a ≤ b) :
    ∃ (W : Submodule (ZMod p) (V p n)) (L : Mat p n),
      (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ Fintype.card W ∧
      ((offsets m (P.T h) (P.M h)).card : ℝ) ≤ (p : ℝ) ^ b ∧
      (∀ x ∈ W, L x - P.M h x ∈ offsets m (P.T h) (P.M h)) ∧
      ∀ x ∈ W, (p : ℝ) ^ (-b) * wordScale p n m ≤ (probes P m h W L x).card := by
  obtain ⟨D, hDT, hhalf, hmany⟩ := pop m p n hm hp (P.T h) q hs
  obtain ⟨U, hu, hsub⟩ := model m H hm hH hyp p n hp (P.T h) D q hs hDT hhalf
  let E := offsets m (P.T h) (P.M h)
  have hc : (E.card : ℝ) ≤ (p : ℝ) ^ (2 * m * a) :=
    offset_card (offset_projection P hh hs hqa)
  have hE : ∀ z ∈ U, theta (P.M h) z ∈ E :=
    fun z hz => offset_mem hDT (P.M h) (hsub z hz)
  obtain ⟨L, hL⟩ := linear_section U
  let W := projected U
  refine ⟨W, L, project_subspace U (P.M h) E hE hu hc hcut,
    hc.trans (Real.rpow_le_rpow_of_exponent_le (base_one p) hoff),
    fun x hx => hE (x, L x) (hL x hx), ?_⟩
  intro x hx
  have he := Real.rpow_le_rpow_of_exponent_le (base_one p) (neg_le_neg hpop)
  refine (mul_le_mul_of_nonneg_right he (wordScale_pos p n m).le).trans ?_
  exact (hmany (x, L x) (hsub _ (hL x hx))).trans
    (Nat.cast_le.mpr (many_labels P hd hd' hh W L hx))

end BuildProof

open BuildProof

theorem build : Conjectures.BenGreen.U4Sumset.Build := by
  intro pop model m H hm hH hyp p n _ hp δ hd hd' f P
  let a := cost Q₀ δ
  let q := bits p δ
  let b := budget m p H a q
  obtain ⟨hl, ha, hq, ht, heq⟩ := scales hp hd hd'
  have hqa : q ≤ a / 2 :=
    (le_mul_of_one_le_left hq hl).trans ht
  obtain ⟨hcut, hpop, hcap⟩ := budget_lems hm hH ha hq hl
    (ht.trans (by linarith only [ha]))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hma : a ≤ m * a := le_mul_of_one_le_left (by linarith) hm'
  have hab : a ≤ b := by linarith only [hcap, ha, hma]
  have hoff : 2 * m * a ≤ b := by linarith only [hcap, ha, hma]
  have rows := fun (h : V p n) (hh : h ∈ P.H) =>
    construct_row pop model hm hH hyp hp P (half_pos hd) (by linarith) hh
      (scale_small P (half_pos hd) (by linarith) hq heq hh) hqa hcut hpop hoff
  choose! W L hlarge hsize hmem hmany using rows
  refine ⟨{
    I := LabelWord p n P.J m
    s := wordScale p n m
    pos := wordScale_pos p n m
    mass := row_mass P hab
    U := W
    large := hlarge
    L := L
    menu := menu P.J m
    cap := label_menu_card hm P hcap
    A := wordMatrix P
    c := wordConst P
    r := fun h => probes P m h (W h) (L h)
    sub := fun _ _ _ => filter_subset _ _
    many := hmany
    eqn := ?_
    E := fun h => offsets m (P.T h) (P.M h)
    size := hsize
    mem := ?_
  }⟩
  · intro h _ x i hi
    exact (mem_filter.mp hi).2.2
  · intro h hh x i hi
    exact hmem h hh x (mem_filter.mp hi).2.1

end

end Conjectures.BenGreen.U4Sumset
