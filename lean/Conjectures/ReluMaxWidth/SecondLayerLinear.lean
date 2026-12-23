import Mathlib

-- Mathematical route adapted from the opposite-input argument of
-- JayPiZimmermann/Max_Caterpillar, research/sN/frontierN/overnight_general_antipodal.md
-- (revision f46e7c73ff56588649416d1edb09b60d10799fc4).
-- All the formal arguments, including the dimension and ray lemmas, are given here.
namespace ReluSecondWidth
open Module
noncomputable section

variable {N p q : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ
def coord (i : Fin N) : Form N := LinearMap.proj i

-- A generic vector detects all linear relations of the form x_i + x_j = 0.
private theorem detectPair (V : Submodule ℝ (Vec N)) :
    ∃ x ∈ V, ∀ i j, x i + x j = 0 → ∀ y ∈ V, y i + y j = 0 := by
  classical
  let I := {ij : Fin N × Fin N // ∃ y ∈ V, y ij.1 + y ij.2 ≠ 0}
  let f : I → Module.Dual ℝ (Vec N) := fun ij => coord ij.val.1 + coord ij.val.2
  obtain ⟨x, hx, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V f
    (fun ij => ij.property)
  refine ⟨x, hx, ?_⟩
  intro i j he y hy
  by_contra hh
  exact h ⟨(i,j), y, hy, hh⟩ he

private theorem finrank_cut (V : Submodule ℝ (Vec N)) (f : Form N) :
    finrank ℝ V ≤ finrank ℝ (V ⊓ LinearMap.ker f : Submodule ℝ (Vec N)) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker f)
  have ht := (V ⊔ LinearMap.ker f : Submodule ℝ (Vec N)).finrank_le
  have hf := f.finrank_range_add_finrank_ker
  have hr := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hr
  omega

private theorem symmDim (S : Finset (Fin N)) (V : Submodule ℝ (Vec N))
    (hs : ∀ x ∈ V, ∀ i, i ∉ S → x i = 0)
    (hbal : ∀ x ∈ V, ∀ i j, (∀ k, x k ≤ x i) → (∀ k, x j ≤ x k) → x i + x j ≤ 0) :
    2 * finrank ℝ V ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    obtain ⟨x, hx, hxgen⟩ := detectPair V
    by_cases h0 : x = 0
    · have hbot : V = ⊥ := by
        apply eq_bot_iff.mpr
        intro y hy
        change y = 0
        funext i
        have h := hxgen i i (by simp [h0]) y hy
        change y i = 0
        linarith
      subst V
      simp
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hem
      exact h0 (funext fun i => (hem ⟨i, Finset.mem_univ i⟩).elim)
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x hne
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ x hne
    have hi' : ∀ k, x k ≤ x i := fun k => hi k (Finset.mem_univ k)
    have hj' : ∀ k, x j ≤ x k := fun k => hj k (Finset.mem_univ k)
    have hsum : x i + x j = 0 := by
      have h := hbal x hx i j hi' hj'
      have h' := hbal (-x) (V.neg_mem hx) j i
        (fun k => neg_le_neg (hj' k)) (fun k => neg_le_neg (hi' k))
      simp only [Pi.neg_apply] at h'
      linarith
    have hpos : 0 < x i := by
      by_contra! h
      apply h0
      funext k
      change x k = 0
      linarith [hi' k, hj' k]
    have hneg : x j < 0 := by linarith
    have hji : j ≠ i := fun e => by rw [e] at hneg; linarith
    have his : i ∈ S := by by_contra hi0; exact hpos.ne' (hs x hx i hi0)
    have hjs : j ∈ S := by by_contra hj0; exact hneg.ne (hs x hx j hj0)
    have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji,hjs⟩
    let W := V ⊓ LinearMap.ker (coord i)
    have hw := ih ((S.erase i).erase j)
      (lt_trans (Finset.erase_ssubset hje) (Finset.erase_ssubset his)) W
      (by
        intro y hy k hk
        have hiy : y i = 0 := hy.2
        have hjy : y j = 0 := by linarith [hxgen i j hsum y hy.1]
        by_cases hi0 : k = i
        · exact hi0.symm ▸ hiy
        by_cases hj0 : k = j
        · exact hj0.symm ▸ hjy
        exact hs y hy.1 k (fun hks => hk (Finset.mem_erase.mpr
          ⟨hj0, Finset.mem_erase.mpr ⟨hi0,hks⟩⟩)))
      (fun y hy => hbal y hy.1)
    rw [Finset.card_erase_of_mem hje, Finset.card_erase_of_mem his] at hw
    have hc : 2 ≤ S.card := by
      have hjp := Finset.card_pos.mpr (show (S.erase i).Nonempty from ⟨j,hje⟩)
      rw [Finset.card_erase_of_mem his] at hjp
      omega
    have hcut : finrank ℝ V ≤ finrank ℝ W + 1 := finrank_cut V (coord i)
    omega

def Computes (F : Vec N → ℝ) : Prop :=
  ∀ x i, (∀ l, x l ≤ x i) → F x = x i

def clip (a b : ℝ) : ℝ :=
  if 0 < a then b else if a = 0 then max 0 b else 0

def term (v a : Vec q) (G : Vec N → Vec q) (x : Vec N) :=
  ∑ j, v j * clip (a j) (G x j)

-- On the joint kernel of q - 2 forms, bound the maximum plus the minimum
-- by one further linear form. Its kernel has symmetric extrema.
private theorem compareEnds
    (v a b w : Vec q) (G H : Vec N → Vec q) (L : Fin q → Form N)
    (hg : Computes (term v a G)) (hh : Computes (term v b H))
    (hd : ∀ j x, G x j - H (-x) j = L j x)
    (n m : Fin q) (hnm : n ≠ m)
    (hpair : ∀ j, j = n ∨ j = m → ∀ s t,
      v j * (clip (a j) s - clip (b j) t) ≤ w j * (s - t))
    (hrest : ∀ j, j ≠ n → j ≠ m → ∀ s, clip (a j) s = clip (b j) s) :
    N + 2 ≤ 2 * q := by
  classical
  let S := (Finset.univ.erase n).erase m
  let T : Vec N →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun j : S => L j.val)
  let B : Form N := ∑ j, w j • L j
  let V := LinearMap.ker T ⊓ LinearMap.ker B
  have hb : ∀ x ∈ V, ∀ i k, (∀ l, x l ≤ x i) → (∀ l, x k ≤ x l) → x i + x k ≤ 0 := by
    intro x hx i k hi hk
    have hG := hg x i hi
    have hH := hh (-x) k (fun l => neg_le_neg (hk l))
    have hx0 : T x = 0 := hx.1
    have hx1 : B x = 0 := hx.2
    have he : term v a G x - term v b H (-x) ≤ B x := by
      simp only [term, B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      by_cases h : j = n ∨ j = m
      · rw [← hd j x]
        exact hpair j h _ _
      · push Not at h
        have hjs : j ∈ S := Finset.mem_erase.mpr
          ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ j⟩⟩
        have hj0 : L j x = 0 := congrFun hx0 (⟨j,hjs⟩ : S)
        have hj : G x j = H (-x) j := sub_eq_zero.mp ((hd j x).trans hj0)
        rw [hj, hrest j h.1 h.2, sub_self, hj0, mul_zero, mul_zero]
    rw [hG, hH, hx1, Pi.neg_apply, sub_neg_eq_add] at he
    exact he
  have hdim := symmDim Finset.univ V (fun _ _ i h => (h (Finset.mem_univ i)).elim) hb
  rw [Finset.card_univ, Fintype.card_fin] at hdim
  have hcut : finrank ℝ (LinearMap.ker T) ≤ finrank ℝ V + 1 := finrank_cut _ B
  have hr := T.finrank_range_add_finrank_ker
  have hle := (LinearMap.range T).finrank_le
  have hm : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩
  have hq : 2 ≤ q := by
    have tmp := Finset.card_pos.mpr (show (Finset.univ.erase n).Nonempty from ⟨m,hm⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin] at tmp
    omega
  have hcard : S.card = q - 2 := by
    simp only [S, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ n),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [Module.finrank_pi, Fintype.card_coe, hcard] at hle
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  omega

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

private theorem diag (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0)) (d : ℝ) :
    Computes (term v (slope W U (fun _ => d)) (intercept W U (fun _ => d))) := by
  intro x i hi
  let z : Vec N := fun _ => d
  have hn := network_event W 0 U 0 v 0 z x
  have hv : ∀ᶠ t : ℝ in atTop,
      t * (∑ j, v j * max 0 (slope W U z j)) +
        term v (slope W U z) (intercept W U z) x = t*d + x i := by
    filter_upwards [hn] with t ht
    have he := h (t • z + x) i (by
      intro k
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add_right (hi k) _)
    simpa only [term, intercept, Pi.zero_apply, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, z] using ht.symm.trans he
  exact (affine_unique hv).2

private theorem diag_signs (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0)) (i : Fin N) :
    (∃ n, 0 < v n ∧ 0 < slope W U (fun _ => 1) n) ∧
    (∃ m, v m < 0 ∧ 0 < slope W U (fun _ => -1) m) := by
  have he (d : ℝ) : (∑ j, v j * max 0 (slope W U (fun _ => d) j)) = d := by
    simpa only [network, slope, Pi.zero_apply, add_zero] using h (fun _ => d) i (fun _ => le_rfl)
  constructor
  · by_contra! hbad
    have hn : (∑ j, v j * max 0 (slope W U (fun _ => 1) j)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      rcases le_or_gt (v j) 0 with h0|h0
      · exact mul_nonpos_of_nonpos_of_nonneg h0 (le_max_left _ _)
      rw [max_eq_left (hbad j h0), mul_zero]
    rw [he] at hn
    exact one_pos.not_ge hn
  · by_contra! hbad
    have hn : 0 ≤ ∑ j, v j * max 0 (slope W U (fun _ => -1) j) := by
      apply Finset.sum_nonneg
      intro j _
      rcases le_or_gt 0 (v j) with h0|h0
      · exact mul_nonneg h0 (le_max_left _ _)
      rw [max_eq_left (hbad j h0), mul_zero]
    rw [he] at hn
    linarith

def factor (a : ℝ) := if 0 < a then (2:ℝ) else if a = 0 then 1 else 0

private theorem clip_same (a b : ℝ) : clip a b - clip a (-b) = factor a * b := by
  simp only [clip, factor, max_def]
  split_ifs <;> linarith

private theorem clip_flip (a b : ℝ) : clip a b - clip (-a) (-b) = b := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · simp [clip, not_lt_of_ge ha.le, ha.ne, neg_pos.mpr ha]
  · simp only [clip, max_def, neg_zero]
    split_ifs <;> linarith
  · simp [clip, ha, not_lt_of_ge (neg_nonpos.mpr ha.le), ha.ne']

private theorem multi (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (z : Vec N) (h : Computes (term v (slope W U z) (intercept W U z)))
    (n m : Fin q) (hnm : n ≠ m)
    (hn : slope W U z n ≠ 0) (hm : slope W U z m ≠ 0) :
    N + 2 ≤ 2 * q := by
  let w : Vec q := fun j => if 0 < slope W U z j then v j else 0
  let L : Fin q → Form N := fun j =>
    ∑ k, (U j k * factor (row (W k) z)) • row (W k)
  refine compareEnds v _ _ w _ _ L h h ?_ n m hnm ?_ (fun _ _ _ _ => rfl)
  · intro j x
    simp only [intercept, L, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, map_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [← mul_sub, clip_same, mul_assoc])
  · intro j hj s t
    have hj0 : slope W U z j ≠ 0 := by rcases hj with rfl | rfl <;> assumption
    by_cases hjp : 0 < slope W U z j
    · simp [clip, w, hjp]
    · simp [clip, w, hjp, hj0]

private theorem twoEnds (W : Fin p → Vec N) (U : Fin q → Vec p) (v : Vec q)
    (h : Computes (network W 0 U 0 v 0)) (i : Fin N) :
    N + 2 ≤ 2 * q := by
  let z : Vec N := fun _ => 1
  have hp : Computes (term v (slope W U z) (intercept W U z)) := diag W U v h 1
  have hm : Computes (term v (slope W U (-z)) (intercept W U (-z))) := diag W U v h (-1)
  obtain ⟨⟨n, hvn, hn⟩, ⟨m, hvm, hM⟩⟩ := diag_signs W U v h i
  have hnm : n ≠ m := by intro he; subst m; linarith
  change 0 < slope W U z n at hn
  change 0 < slope W U (-z) m at hM
  by_cases hp2 : ∃ j, n ≠ j ∧ slope W U z j ≠ 0
  · obtain ⟨j,hj,hd⟩ := hp2
    exact multi W U v z hp n j hj hn.ne' hd
  by_cases hm2 : ∃ j, m ≠ j ∧ slope W U (-z) j ≠ 0
  · obtain ⟨j,hj,hd⟩ := hm2
    exact multi W U v (-z) hm m j hj hM.ne' hd
  push Not at hp2 hm2
  let L : Fin q → Form N := fun j => ∑ k, U j k • row (W k)
  refine compareEnds v _ _ v _ _ L hp hm ?_ n m hnm ?_ ?_
  · intro j x
    simp only [intercept, L, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, map_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [← mul_sub, clip_flip])
  · intro j hj s t
    rcases hj with rfl | rfl
    · rw [hm2 _ hnm.symm]
      simp only [clip, ite_eq_left hn, lt_self_iff_false, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right 0 t) s) hvn.le
    · rw [hp2 _ hnm]
      simp only [clip, ite_eq_left hM, lt_self_iff_false, ↓reduceIte]
      exact mul_le_mul_of_nonpos_left (sub_le_sub (le_max_right 0 s) (le_refl t)) hvm.le
  · intro j hjn hjm t
    rw [hp2 _ hjn.symm, hm2 _ hjm.symm]

end

end ReluSecondWidth

open ReluSecondWidth in
theorem Conjectures.ReluMaxWidth.SecondLayerLinear : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    ∀ N p q : ℕ, 1 ≤ N → Rep N p q → N + 2 ≤ 2 * q) := by
  dsimp only
  intro N p q hN
  rintro ⟨W, a, U, b, v, c, h⟩
  have hnet : Computes (network W a U b v c) := by
    intro x i hi
    obtain ⟨j,hj,he⟩ := h x
    have heq := le_antisymm (hi j) (hj i)
    simpa only [network, row_apply, heq] using he
  exact twoEnds W U v (homogenize W a U b v c hnet) ⟨0,hN⟩
