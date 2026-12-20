import Conjectures.LonelyRunner.ThreeSupportRelationRanks

/- Quotient coordinate and character calculations adapted from
Conjectures.LonelyRunner.ThreeSupportRelationRanks and the character argument
of qubyyang in TwoSupportRelationComponents, Apache-2.0. -/
open Finset Module Submodule
open scoped Classical
noncomputable section
namespace BlockOverlap

variable {m p : ℕ} [Fact p.Prime]
abbrev V (m p : ℕ) := Fin m → ZMod p

def R (u : V m p) (H : ℕ) (h : (Fin m) → ℤ) : Prop :=
  (∀ j, (h j).natAbs ≤ H) ∧
  (univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
  (∑ j, (h j : ZMod p) * u j) = 0

def row (p : ℕ) (h : (Fin m) → ℤ) : V m p := fun i => (h i : ZMod p)

def rows (u : V m p) (H : ℕ) : Set (V m p) :=
  {v | ∃ h, row p h = v ∧ R u H h}

def S (u : V m p) (H : ℕ) := span (ZMod p) (rows u H)

def axis (u : V m p) (H : ℕ) (i : (Fin m)) : V m p ⧸ S u H :=
  (S u H).mkQ ((Pi.basisFun (ZMod p) (Fin m)) i)

theorem axis_span (u : V m p) (H : ℕ) :
    span (ZMod p) (Set.range (axis u H)) = ⊤ := by
  rw [show axis u H = (S u H).mkQ ∘ (Pi.basisFun (ZMod p) (Fin m)) from rfl,
    Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr (S u H).mkQ_surjective]

theorem axis_ne (u : V m p) (hu : ∀ i, u i ≠ 0) (H : ℕ) (i : (Fin m)) : axis u H i ≠ 0 := by
  intro h
  have he : (Pi.basisFun (ZMod p) (Fin m)) i ∈ S u H := by
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker]
    exact h
  let φ : V m p →ₗ[ZMod p] ZMod p := ∑ i : (Fin m), (u i) • LinearMap.proj i
  have hφ (v : V m p) : φ v = ∑ j, v j * u j := by
    simp [φ, LinearMap.sum_apply, mul_comm]
  have hs : S u H ≤ LinearMap.ker φ := by
    apply span_le.mpr
    rintro v ⟨h, rfl, -, -, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    exact hv
  have hz := LinearMap.mem_ker.mp (hs he)
  rw [hφ, Pi.basisFun_apply] at hz
  exact hu i (by simpa [Pi.single_apply] using hz)


section
variable {F W : Type} [Field F] [AddCommGroup W] [Module F W]
  {v : (Fin m) → W}


lemma dimOn {A : Finset (Fin m)} (ha : LinearIndepOn F v ↑A) :
    finrank F (span F (v '' (A : Set (Fin m)))) = A.card := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card ha).trans (Fintype.card_coe A)

lemma chooseAxis {r : ℕ} (htop : span F (Set.range v) = ⊤)
    (hd : r ≤ finrank F W) :
    ∃ A : Finset (Fin m), A.card = r ∧ LinearIndepOn F v ↑A := by
  classical
  obtain ⟨b, -, -, hs, hb⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v ∅ by simp) (Set.empty_subset (Set.univ : Set (Fin m)))
  have he : span F (v '' b) = ⊤ := by
    rw [Set.image_univ] at hs
    exact top_unique (htop ▸ (span_le.mpr hs : span F (Set.range v) ≤ span F (v '' b)))
  have hi : LinearIndepOn F v ↑b.toFinset := by simpa
  have hc := dimOn hi
  rw [Set.coe_toFinset, he, finrank_top] at hc
  obtain ⟨A, ha, hr⟩ := exists_subset_card_eq (hd.trans_eq hc)
  exact ⟨A, hr, hi.mono (coe_subset.mpr ha)⟩

end

lemma zeroRow {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A)
    {h : (Fin m) → ℤ} (rh : R u H h) (hh : ∀ i, i ∉ A → h i = 0) (hp : H < p) :
    ∀ i, h i = 0 := by
  have hz : ∑ i ∈ A, (h i : ZMod p) • axis u H i = 0 := by
    have hmem : row p h ∈ S u H := subset_span (show row p h ∈ rows u H from ⟨h,rfl,rh⟩)
    have he : (∑ i ∈ A, (h i : ZMod p) • (Pi.basisFun (ZMod p) (Fin m)) i) = row p h := by
      ext j
      by_cases hj : j ∈ A
      · simp [Pi.basisFun_apply, Pi.single_apply, hj, row]
      · simp [Pi.basisFun_apply, Pi.single_apply, hj, row, hh j hj]
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker, ← he, map_sum] at hmem
    simp only [map_smul] at hmem
    exact hmem
  intro i
  by_cases hi : i ∈ A
  · have hv := (linearIndepOn_iff'.mp ha) A (fun j => (h j : ZMod p)) (by rfl) hz i hi
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) p).mp hv
    have dvd : p ∣ (h i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    exact (not_le.mpr (lt_of_le_of_lt (rh.1 i) hp)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd)
  · exact hh i hi

lemma clean3 {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : (Fin m)} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H) (hc' : c.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j + (c : ZMod p)*u k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let h : (Fin m) → ℤ := fun l => if l=i then a else if l=j then b else if l=k then c else 0
  have h0 := fun (l : (Fin m)) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) =>
    show h l = 0 by simp [h,hli,hlj,hlk]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j,k} : Finset (Fin m)).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2.1 hn.2.2)
      · simp [hij,hik,hjk]
    · rw [← sum_subset (subset_univ ({i,j,k} : Finset (Fin m))) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2.1 hn.2.2]; simp)]
      simp [h,hij,hik,hjk,hij.symm,hik.symm,hjk.symm,← add_assoc,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j,
    by simpa [h,hik.symm,hjk.symm] using hz k⟩


lemma clean2 {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : (Fin m)} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (a b : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j = 0) :
    a = 0 ∧ b = 0 := by
  let h : (Fin m) → ℤ := fun l => if l=i then a else if l=j then b else 0
  have h0 := fun (l : (Fin m)) (hli : l ≠ i) (hlj : l ≠ j) =>
    show h l = 0 by simp [h,hli,hlj]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j} : Finset (Fin m)).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2)
      · simp [hij]
    · rw [← sum_subset (subset_univ ({i,j} : Finset (Fin m))) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2]; simp)]
      simp [h,hij,hij.symm,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j⟩

lemma boxBound {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p) (hc : 3 ≤ A.card) :
    (H+1)^3 ≤ p := by
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hB
  have hi := hBA (show i ∈ ({i,j,k} : Finset (Fin m)) by simp)
  have hj := hBA (show j ∈ ({i,j,k} : Finset (Fin m)) by simp)
  have hk := hBA (show k ∈ ({i,j,k} : Finset (Fin m)) by simp)
  let f : Fin (H+1) × Fin (H+1) × Fin (H+1) → ZMod p :=
    fun v => (v.1.val : ZMod p) * u i + (v.2.1.val : ZMod p) * u j + (v.2.2.val : ZMod p) * u k
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
    dsimp only [f] at h
    obtain ⟨h₁,h₂,h₃⟩ := clean3 ha hp hi hj hk hij hik hjk ((a.val : ℤ) - d.val)
      ((b.val : ℤ) - e.val) ((c.val : ℤ) - g.val) (by omega) (by omega) (by omega)
      (by push_cast; rw [sub_mul,sub_mul,sub_mul,sub_add_sub_comm,sub_add_sub_comm,h,sub_self])
    exact Prod.ext (Fin.ext (by simp only; omega)) (Prod.ext (Fin.ext (by simp only; omega))
      (Fin.ext (by simp only; omega)))
  have h := Fintype.card_le_of_injective _ hf
  simpa [ZMod.card, pow_succ, mul_assoc] using h



lemma pairBound {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p) (hc : A.card = 2) :
    (H+1)^2 ≤ p := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  let f : Fin (H+1) × Fin (H+1) → ZMod p :=
    fun v => (v.1.val : ZMod p) * u i + (v.2.val : ZMod p) * u j
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    dsimp only [f] at he
    obtain ⟨h₁,h₂⟩ := clean2 ha hp (by simp : i ∈ ({i,j} : Finset (Fin m)))
      (by simp : j ∈ ({i,j} : Finset (Fin m))) hij ((a.val : ℤ) - c.val)
      ((b.val : ℤ) - d.val) (by omega) (by omega)
      (by push_cast; rw [sub_mul,sub_mul,sub_add_sub_comm,he,sub_self])
    exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
  simpa [ZMod.card, pow_two] using Fintype.card_le_of_injective _ hf

lemma partitionAxes {u : V m p} {H : ℕ} (hu : ∀ i, u i ≠ 0) (hp : H < p)
    (hd : 2 ≤ finrank (ZMod p) (V m p ⧸ S u H)) :
    ∃ A : Finset (Fin m), A.Nonempty ∧ (∃ j : Fin m, j ∉ A) ∧
      ∀ i ∈ A, ∀ j : Fin m, j ∉ A →
        ∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H →
          (a : ZMod p) * u i + (b : ZMod p) * u j = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨B,hB,hind⟩ := chooseAxis (axis_span u H) hd
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hB
  let v := axis u H
  let U := span (ZMod p) ({v x} : Set (V m p ⧸ S u H))
  let A := univ.filter fun i => v i ∈ U
  have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _, subset_span (Set.mem_singleton _)⟩
  have hproper : ∃ j, j ∉ A := by
    by_contra! hall
    have hle : span (ZMod p) (Set.range v) ≤ U :=
      span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_filter.mp (hall i)).2)
    rw [show span (ZMod p) (Set.range v) = ⊤ from axis_span u H] at hle
    have hdim := finrank_mono hle
    rw [finrank_top, show finrank (ZMod p) U = 1 from
      finrank_span_singleton (axis_ne u hu H x)] at hdim
    omega
  refine ⟨A,⟨x,hx⟩,hproper,?_⟩
  intro i hi j hj
  have hij : i ≠ j := by rintro rfl; contradiction
  have hvi : v i ∈ U := (mem_filter.mp hi).2
  have hvj : v j ∉ U := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hpair : LinearIndepOn (ZMod p) v ↑({j,i} : Finset (Fin m)) := by
    rw [coe_insert, coe_singleton]
    apply LinearIndepOn.insert (linearIndepOn_singleton_iff (ZMod p) |>.mpr (axis_ne u hu H i))
    rw [Set.image_singleton]
    exact fun h => hvj (span_le.mpr (Set.singleton_subset_iff.mpr hvi) h)
  exact clean2 hpair hp (by simp) (by simp) hij

open RankThree in
lemma productMean {u v : ZMod p} {H : ℕ}
    (clearPair : ∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H →
      (a : ZMod p)*u + (b : ZMod p)*v = 0 → a = 0 ∧ b = 0)
    {f g : ZMod p → ℝ} {m n : ℝ}
    (hf : Wave H (u) f m) (hg : Wave H (v) g n) :
    ∑ l, f l * g l = m * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u + (a.2 : ZMod p)*v
  let w := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t w (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := clearPair a b (inBand h₁) (inBand h₂) he
    rfl)
  apply Complex.ofReal_injective
  push_cast

  rw [← hc, ← hd, show c 0 * d 0 = w (0,0) from rfl, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl




open RankThree

def hit (N : ℕ) (x : ℝ) : Prop :=
  min (Int.fract x) (1 - Int.fract x) ≤ 1 / (N : ℝ)

lemma hit_iff {N : ℕ} (hn : 20 ≤ N) (x : ℝ) :
    hit N x ↔ Int.fract (x - (-1 / (N : ℝ))) ≤ 2 / (N : ℝ) := by
  have hN : (20 : ℝ) ≤ N := by exact_mod_cast hn
  have hpos : (0 : ℝ) < N := by linarith
  have hsmall : (1 : ℝ) / N < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have h0 : (0 : ℝ) < 1 / N := by positivity
  rw [hit, min_le_iff, neg_div, sub_neg_eq_add, ← Int.fract_fract_add]
  have htwice : (2:ℝ) / N = 1 / (N:ℝ) + 1 / (N:ℝ) := by ring
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  by_cases he : 1 - Int.fract x ≤ 1 / (N : ℝ)
  · have he' : ⌊Int.fract x + 1 / (N : ℝ)⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have hh : Int.fract (Int.fract x + 1 / (N:ℝ)) = Int.fract x + 1 / (N:ℝ) - 1 := by
      rw [Int.fract, he', Int.cast_one]
    rw [hh]
    exact iff_of_true (Or.inr he) (by linarith)
  · rw [show Int.fract (Int.fract x + 1 / (N:ℝ)) = Int.fract x + 1 / (N:ℝ) from Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, or_iff_left he]
    constructor <;> intro <;> linarith

def phase (u : ZMod p) (z : ℝ) (l : ZMod p) : ℝ := z + ((l*u).val : ℝ)/(p : ℝ)

lemma approximate {N : ℕ} (hn : 20 ≤ N) (u : ZMod p) (z : ℝ) :
    ∃ v q : ZMod p → ℝ,
      Wave (20*N-1) u v (2/(N:ℝ)) ∧
      Wave (20*N-1) u q (1/(20*(N:ℝ))) ∧
      ∀ l, 0 ≤ v l ∧ v l ≤ 1 ∧
        |(if hit N (phase u z l) then (1:ℝ) else 0) - v l| ≤ q l := by
  obtain ⟨a,b,ha,hb,hc,-,-,h⟩ :=
    RankThree.Sandwich.1 (20*N) 40 (by decide) (by omega) (-1/(N:ℝ))
  have hlen : (40:ℕ) / ((20*N:ℕ) : ℝ) = 2/(N:ℝ) := by
    have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    push_cast
    field_simp
    ring
  refine ⟨fun l => poly (20*N-1) a (phase u z l), fun l => poly (20*N-1) b (phase u z l),
    wave_poly (fun k => (hc k).1) ?_ u z, wave_poly (fun k => (hc k).2) ?_ u z, fun l => ?_⟩
  · rw [ha, ← hlen]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · have hs := h (phase u z l)
    dsimp only [poly,band,ePhase]
    rw [hit_iff hn]
    rw [hlen, show 1 - ((20*N:ℕ) : ℤ) = -((20*N-1:ℕ):ℤ) by omega,
      show ((20*N:ℕ) : ℤ) - 1 = ((20*N-1:ℕ):ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs

lemma simultaneous {N : ℕ} (hn : 20 ≤ N) {u v : ZMod p}
    (h : ∀ a b : ℤ, a.natAbs ≤ 20*N-1 → b.natAbs ≤ 20*N-1 →
      (a : ZMod p)*u + (b : ZMod p)*v = 0 → a = 0 ∧ b = 0) (s t : ℝ) :
    (19:ℝ)/(5*(N:ℝ)^2) ≤
      ((univ.filter (fun l => hit N (phase u s l) ∧ hit N (phase v t l))).card : ℝ) / p := by
  obtain ⟨a,b,ha,hb,hab⟩ := approximate hn u s
  obtain ⟨c,d,hc,hd,hcd⟩ := approximate hn v t
  have bound (l : ZMod p) : a l*c l - b l*c l - a l*d l ≤
      if hit N (phase u s l) ∧ hit N (phase v t l) then (1:ℝ) else 0 := by
    obtain ⟨ha0,ha1,he⟩ := hab l
    obtain ⟨hc0,hc1,hf⟩ := hcd l
    have hb0 := (abs_nonneg _).trans he
    have hd0 := (abs_nonneg _).trans hf
    by_cases hu : hit N (phase u s l)
    · by_cases hv : hit N (phase v t l)
      · rw [ite_eq_left ⟨hu,hv⟩]
        nlinarith [mul_nonneg hb0 hc0, mul_nonneg ha0 hd0]
      · rw [ite_eq_right (fun e => hv e.2)]
        rw [ite_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hc0] at hf
        nlinarith [mul_nonneg hb0 hc0, mul_le_mul_of_nonneg_left hf ha0]
    · rw [ite_eq_right (fun e => hu e.1)]
      rw [ite_eq_right hu, zero_sub, abs_neg, abs_of_nonneg ha0] at he
      nlinarith [mul_nonneg ha0 hd0, mul_le_mul_of_nonneg_right he hc0]
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply (le_div_iff₀ hp).mpr
  have hsum := sum_le_sum (s := univ) (fun l _ => bound l)
  rw [sum_sub_distrib, sum_sub_distrib, productMean h ha hc, productMean h hb hc,
    productMean h ha hd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hsum
  refine le_trans (le_of_eq ?_) hsum
  field_simp
  ring

end BlockOverlap
end

open BlockOverlap




theorem Conjectures.LonelyRunner.PrimeBlockMultiComponentPrimeAndOverlapFloor : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (N p : ℕ) (hp : p.Prime), 20 ≤ N → N ^ 2 < p →
    haveI : Fact p.Prime := ⟨hp⟩
    let m := N - 1 - 2 * N / 5
    let H := 20 * N - 1
    let W : (Fin m → ZMod p) → Submodule (ZMod p) (Fin m → ZMod p) := fun r =>
      Submodule.span (ZMod p) {y : Fin m → ZMod p | ∃ h : Fin m → ℤ,
        (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
        (∀ j, (h j).natAbs ≤ H) ∧
        (∑ j, (h j : ZMod p) * r j) = 0 ∧
        ∀ j, y j = (h j : ZMod p)}
    ∀ r : Fin m → ZMod p, (∀ j, r j ≠ 0) →
    Module.finrank (ZMod p) (W r) ≤ m - 2 →
    400 * N ^ 2 < p ∧
    (Module.finrank (ZMod p) (W r) ≤ m - 3 → 8000 * N ^ 3 < p) ∧
    ∃ S : Finset (Fin m), S.Nonempty ∧ (∃ j : Fin m, j ∉ S) ∧
      ∀ i ∈ S, ∀ j : Fin m, j ∉ S →
        (∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H →
          (a : ZMod p) * r i + (b : ZMod p) * r j = 0 → a = 0 ∧ b = 0) ∧
        ∀ θ₁ θ₂ : ℝ, (19 : ℝ) / (5 * (N : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun x : ZMod p =>
            ρ (θ₁ + ((x * r i).val : ℝ) / (p : ℝ)) ≤ 1 / (N : ℝ) ∧
            ρ (θ₂ + ((x * r j).val : ℝ) / (p : ℝ)) ≤ 1 / (N : ℝ))).card : ℝ) / (p : ℝ)) := by
  classical
  intro ρ N p hp hN hNp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro m H W r hr hrank
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hH : H < p := by dsimp [H]; nlinarith [Nat.sub_le (20*N) 1]
  have hW : W r = BlockOverlap.S r H := by
    dsimp only [W,BlockOverlap.S]
    congr 1
    ext y
    constructor
    · rintro ⟨h,hs,hb,hz,hy⟩
      exact ⟨h,funext fun j => (hy j).symm,hb,hs,hz⟩
    · rintro ⟨h,rfl,hb,hs,hz⟩
      exact ⟨h,hs,hb,hz,fun j => rfl⟩
  have hdim := (BlockOverlap.S r H).finrank_quotient_add_finrank
  rw [show finrank (ZMod p) (V m p) = m by simp [V]] at hdim
  have corank (a b m k : ℕ) (he : a + b = m) (hk : k ≤ m) (hb : b ≤ m - k) : k ≤ a := by omega
  rw [hW] at hrank
  have hd : 2 ≤ finrank (ZMod p) (V m p ⧸ BlockOverlap.S r H) := corank _ _ _ 2 hdim (by omega) hrank
  have hlen : H+1 = 20*N := by dsimp [H]; omega
  refine ⟨?_,?_,?_⟩
  · obtain ⟨A,hA,ha⟩ := chooseAxis (axis_span r H) hd
    have h := pairBound ha hH hA
    rw [hlen] at h
    have hs := lt_of_le_of_ne h (fun e => Nat.Prime.not_prime_pow (x := 20*N) (by decide : 2 ≤ 2) (e.symm ▸ hp))
    norm_num [mul_pow] at hs; exact hs
  · intro h3
    rw [hW] at h3
    obtain ⟨A,hA,ha⟩ := chooseAxis (axis_span r H)
      (corank _ _ _ 3 hdim hm h3)
    have h := boxBound ha hH hA.ge
    rw [hlen] at h
    have hs := lt_of_le_of_ne h (fun e => Nat.Prime.not_prime_pow (x := 20*N) (by decide : 2 ≤ 3) (e.symm ▸ hp))
    norm_num [mul_pow] at hs; exact hs
  · obtain ⟨A,hA,hj,ha⟩ := partitionAxes hr hH hd
    refine ⟨A,hA,hj,?_⟩
    intro i hi j hj
    exact ⟨ha i hi j hj, simultaneous hN (ha i hi j hj)⟩


