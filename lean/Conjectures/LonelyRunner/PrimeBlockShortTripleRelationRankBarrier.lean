import Conjectures.LonelyRunner.ThreeSupportRelationRanks

/- Quotient coordinate and character calculations adapted from
Conjectures.LonelyRunner.ThreeSupportRelationRanks and the character argument
of qubyyang in TwoSupportRelationComponents, Apache-2.0. -/
open Finset Module Submodule
open scoped Classical
noncomputable section
namespace BlockBarrier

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

lemma chooseBefore [Module.Finite F W] {r : ℕ} {A : Finset (Fin m)} (ha : LinearIndepOn F v ↑A) (hr : r+1 ≤ A.card)
    (i : (Fin m)) (hi : v i ≠ 0) :
    ∃ J : Finset (Fin m), J ⊆ A ∧ i ∉ J ∧ J.card = r ∧ LinearIndepOn F v ↑(insert i J) := by
  classical
  obtain ⟨b,hb,hbi,hs,hl⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v {i} from (linearIndepOn_singleton_iff F).mpr hi)
    (show ({i} : Set (Fin m)) ⊆ insert i (A : Set (Fin m)) by simp)
  have hm : span F (v '' (A : Set (Fin m))) ≤ span F (v '' b) :=
    span_le.mpr ((Set.image_mono (Set.subset_insert i _)).trans hs)
  have ht := finrank_mono hm
  have hli : LinearIndepOn F v ↑b.toFinset := by simpa
  rw [dimOn ha, ← Set.coe_toFinset b, dimOn hli] at ht
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq
    (show r ≤ (b.toFinset.erase i).card by rw [card_erase_of_mem (Set.mem_toFinset.mpr (hbi (by simp)))]; omega)
  refine ⟨J, ?_, fun h => notMem_erase _ _ (hj h), hc, hl.mono ?_⟩
  · intro j h
    have h' := mem_erase.mp (hj h)
    exact (Set.mem_insert_iff.mp (hb (Set.mem_toFinset.mp h'.2))).resolve_left h'.1
  · intro j h
    rcases mem_insert.mp h with rfl|h
    · exact hbi (by simp)
    exact Set.mem_toFinset.mp (mem_erase.mp (hj h)).2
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



open RankThree (Wave band poly ePhase wave_poly inBand freq_cancel)
lemma pairAvg {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : (Fin m)} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    {f g : ZMod p → ℝ} {w n : ℝ}
    (hf : Wave H (u i) f w) (hg : Wave H (u j) g n) :
    ∑ l, f l * g l = w * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u i + (a.2 : ZMod p)*u j
  let w := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t w (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := clean2 ha hp hi hj hij a b (inBand h₁) (inBand h₂) he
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


lemma tripleAvg {u : V m p} {H : ℕ} {A : Finset (Fin m)}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : (Fin m)} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f g h : ZMod p → ℝ} {w n r : ℝ}
    (hf : Wave H (u i) f w) (hg : Wave H (u j) g n) (hh : Wave H (u k) h r) :
    ∑ l, f l * g l * h l = w * n * r * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  obtain ⟨e,he,hh⟩ := hh
  let t := fun a : ℤ × ℤ × ℤ =>
    (a.1 : ZMod p)*u i + (a.2.1 : ZMod p)*u j + (a.2.2 : ZMod p)*u k
  let w := fun a : ℤ × ℤ × ℤ => c a.1 * d a.2.1 * e a.2.2
  have ht := freq_cancel (band H ×ˢ band H ×ˢ band H) (0,0,0) (by simp [band]) t w
    (by simp [t]) (by
    rintro ⟨a,b,c'⟩ hab hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    obtain ⟨rfl,rfl,rfl⟩ := clean3 ha hp hi hj hk hij hik hjk a b c'
      (inBand h₁) (inBand h₂) (inBand h₃) hz
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, ← he, show c 0 * d 0 * e 0 = w (0,0,0) from rfl, ← ht]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,hh,mul_assoc,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl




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


variable {N s : ℕ}

def badInd (N : ℕ) (x : ℝ) : ℝ := if hit N x then 1 else 0

lemma badInd_binary (N : ℕ) (x : ℝ) : badInd N x = 0 ∨ badInd N x = 1 := by
  by_cases h : hit N x <;> simp [badInd,h]

lemma approximate (hn : 20 ≤ N) (hs : 4 ≤ s) (u : ZMod p) (z : ℝ) :
    ∃ v q : ZMod p → ℝ,
      Wave (s*N-1) u v (2/(N:ℝ)) ∧
      Wave (s*N-1) u q (1/((s:ℝ)*(N:ℝ))) ∧
      ∀ l, 0 ≤ v l ∧ v l ≤ 1 ∧
        |(if hit N (phase u z l) then (1:ℝ) else 0) - v l| ≤ q l := by
  obtain ⟨a,b,ha,hb,hc,-,-,h⟩ :=
    RankThree.Sandwich.1 (s*N) (2*s) (by omega) (by nlinarith) (-1/(N:ℝ))
  have hlen : (2*s:ℕ) / ((s*N:ℕ) : ℝ) = 2/(N:ℝ) := by
    have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    push_cast
    field_simp
  refine ⟨fun l => poly (s*N-1) a (phase u z l), fun l => poly (s*N-1) b (phase u z l),
    wave_poly (fun k => (hc k).1) ?_ u z, wave_poly (fun k => (hc k).2) ?_ u z, fun l => ?_⟩
  · rw [ha, ← hlen]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · have hprod : 1 ≤ s*N := by nlinarith
    have hs := h (phase u z l)
    dsimp only [poly,band,ePhase]
    rw [hit_iff hn]
    rw [hlen, show 1 - ((s*N:ℕ) : ℤ) = -((s*N-1:ℕ):ℤ) by omega,
      show ((s*N:ℕ) : ℤ) - 1 = ((s*N-1:ℕ):ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs


def X (u : V m p) (z : Fin m → ℝ) (i : Fin m) (l : ZMod p) := phase (u i) (z i) l

def B (N : ℕ) (u : V m p) (z : Fin m → ℝ) (i : Fin m) (l : ZMod p) := badInd N (X u z i l)

lemma sandwich (u : V m p) (z : Fin m → ℝ) (hn : 20 ≤ N) (hs : 4 ≤ s) :
    ∃ v q : Fin m → ZMod p → ℝ,
      (∀ i, Wave (s*N-1) (u i) (v i) (2/(N:ℝ))) ∧
      (∀ i, Wave (s*N-1) (u i) (q i) (1/((s:ℝ)*N))) ∧
      ∀ l i, (B N u z i l = 0 ∨ B N u z i l = 1) ∧
        0 ≤ v i l ∧ v i l ≤ 1 ∧ |B N u z i l - v i l| ≤ q i l := by
  choose v q hv hq h using fun i => approximate hn hs (u i) (z i)
  exact ⟨v,q,hv,hq,fun l i => ⟨badInd_binary _ _,h i l⟩⟩

lemma countPairs (J : Finset (Fin m)) :
    ∑ j ∈ J, (J.filter (fun k => j < k)).card = J.card.choose 2 := by
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert i J hi ih =>
    have hn : i ∉ J := fun h => lt_irrefl _ (hi i h)
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.choose_succ_succ' J.card 1, Nat.choose_one_right]
    congr 1
    · rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem hi]
    · rw [← ih]
      exact sum_congr rfl (fun j hj => by simp [filter_insert,not_lt.mpr (hi j hj).le])


def overlap (N : ℕ) (u : V m p) (z : (Fin m) → ℝ) (i : (Fin m)) (J : Finset (Fin m)) (l : ZMod p) : ℝ :=
  if B N u z i l = 1 ∧ ∃ j ∈ J, B N u z j l = 1 then 1 else 0

def rate (N s n : ℕ) : ℝ :=
  (n:ℝ) * (2/(N:ℝ) * (2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ)))
   - (n.choose 2 : ℝ) * (2/(N:ℝ) * (2/(N:ℝ)) * (2/(N:ℝ)))

lemma contribution {u : V m p} {z : (Fin m) → ℝ}
    (hn : 20 ≤ N) (hs : 4 ≤ s) (hp : s*N-1 < p)
    (i : (Fin m)) (J : Finset (Fin m)) (hi : i ∉ J)
    (ha : LinearIndepOn (ZMod p) (axis u (s*N-1)) ↑(insert i J)) :
    rate N s J.card * p ≤ ∑ l, overlap N u z i J l := by
  obtain ⟨v,q,hv,hq,h⟩ := sandwich u z hn hs
  have him : i ∈ insert i J := mem_insert_self ..
  have hjm : ∀ j ∈ J, j ∈ insert i J := fun j hj => mem_insert_of_mem hj
  have hd : ∀ j ∈ J, i ≠ j := fun j hj he => hi (he.symm ▸ hj)
  have hl (l : ZMod p) := RankThree.Sandwich.2
    m i J (fun j => B N u z j l) (fun j => v j l) (fun j => q j l) hi (h l)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun l _ => hl l))
  rw [sum_sub_distrib, sum_comm, sum_comm (s := univ) (t := J)]
  have hpairs : (∑ j ∈ J, ∑ l,
      (v i l * v j l - q i l * v j l - q j l * v i l)) =
      J.card * (2/(N:ℝ) * (2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ))) * (p:ℝ) := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_sub_distrib, sum_sub_distrib,
      pairAvg ha hp him (hjm j hj) (hd j hj) (hv i) (hv j),
      pairAvg ha hp him (hjm j hj) (hd j hj) (hq i) (hv j),
      pairAvg ha hp (hjm j hj) him (hd j hj).symm (hq j) (hv i)]
    ring

  have htrip : (∑ j ∈ J, ∑ l, ∑ k ∈ J.filter (fun k => j < k),
        v i l * v j l * v k l) =
      (J.card.choose 2 : ℝ) * (2/(N:ℝ) * (2/(N:ℝ)) * (2/(N:ℝ))) * (p:ℝ) := by
    rw [← countPairs, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_comm,mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun k hkk => ?_)
    obtain ⟨hk', hjk⟩ := mem_filter.mp hkk
    exact tripleAvg ha hp him (hjm j hj) (hjm k hk') (hd j hj) (hd k hk') hjk.ne
      (hv i) (hv j) (hv k)
  rw [hpairs, htrip, rate, sub_mul]


def cover (N : ℕ) (u : V m p) (z : (Fin m) → ℝ) (A : Finset (Fin m)) (l : ZMod p) : ℝ :=
  if ∃ i ∈ A, B N u z i l = 1 then 1 else 0

def saved (N : ℕ) (u : V m p) (z : (Fin m) → ℝ) (A : Finset (Fin m)) : ℝ :=
  (∑ i ∈ A, ∑ l, B N u z i l) - ∑ l, cover N u z A l

lemma saved_insert {N : ℕ} {u : V m p} {z : (Fin m) → ℝ} {J A : Finset (Fin m)}
    {i : (Fin m)} (hi : i ∉ A) (hj : J ⊆ A) :
    (∑ l, overlap N u z i J l) + saved N u z A ≤ saved N u z (insert i A) := by
  have h (l : ZMod p) :
      overlap N u z i J l + cover N u z (insert i A) l ≤ B N u z i l + cover N u z A l := by
    unfold overlap cover
    have he : (∃ j ∈ insert i A, B N u z j l = 1) ↔
        B N u z i l = 1 ∨ (∃ j ∈ A, B N u z j l = 1) := by simp
    have hm : (∃ j ∈ J, B N u z j l = 1) → ∃ j ∈ A, B N u z j l = 1 := by
      rintro ⟨j,hj',hj''⟩
      exact ⟨j,hj hj',hj''⟩
    simp only [he]
    rcases (show B N u z i l = 0 ∨ B N u z i l = 1 from badInd_binary _ _) with h|h
    · simp [h]
    · by_cases hc : ∃ j ∈ J, B N u z j l = 1
      · simp [h,hc,hm hc]
      · simp [h,hc]; split <;> norm_num
  have hs := sum_le_sum (s := univ) (fun l _ => h l)
  rw [sum_add_distrib,sum_add_distrib] at hs
  unfold saved
  rw [sum_insert hi]
  linarith only [hs]

def total (N s n : ℕ) := ∑ k ∈ range n, rate N s k

lemma initial {u : V m p} {z : (Fin m) → ℝ}  (hn : 20 ≤ N) (hs : 4 ≤ s)
    (hp : s*N-1 < p) (A : Finset (Fin m)) (ha : LinearIndepOn (ZMod p) (axis u (s*N-1)) ↑A) :
    total N s A.card * p ≤ saved N u z A := by
  induction A using Finset.induction_on with
  | empty => simp [total,saved,cover]
  | @insert i J hi ih =>
    have h := ih (ha.mono (by simp))
    have h' := contribution (z := z) hn hs hp i J hi ha
    rw [card_insert_of_notMem hi, total, sum_range_succ, add_mul, add_comm]
    exact (add_le_add h' h).trans (saved_insert hi (Subset.refl J))


lemma fullSavings {u : V m p} {z : (Fin m) → ℝ} (hu : ∀ i, u i ≠ 0)
    {r : ℕ} (hn : 20 ≤ N) (hs : 4 ≤ s) (hp : s*N-1 < p)
    (A : Finset (Fin m)) (ha : LinearIndepOn (ZMod p) (axis u (s*N-1)) ↑A) (hc : A.card = r+1) :
    total N s (r+1) * p + ((m:ℝ)-((r:ℝ)+1)) * (rate N s r * p) ≤ saved N u z univ := by
  have step (T : Finset (Fin m)) (ht : Disjoint T A) :
      total N s (r+1)*p + (T.card:ℝ)*(rate N s r*p) ≤ saved N u z (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa [hc] using initial (z := z) hn hs hp A ha
    | @insert i T hi ih =>
      rw [disjoint_insert_left] at ht
      obtain ⟨J,hj,hij,hc',hl⟩ := chooseBefore ha hc.ge i (axis_ne u hu (s*N-1) i)
      have h₀ : i ∉ T ∪ A := by simp [hi, ht.1]
      have h₁ := contribution (z := z) hn hs hp i J hij hl
      rw [hc'] at h₁
      have h₂ := saved_insert (N := N) (z := z) (u := u) h₀ (show J ⊆ T ∪ A from hj.trans subset_union_right)
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, insert_union]
      linarith only [h₁,h₂,ih ht.2]
  have h := step (univ \ A) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ A),card_sdiff_of_subset (subset_univ A),hc] at h
  have hn : r+1 ≤ m := by simpa [hc] using card_le_univ A
  rw [card_univ, Fintype.card_fin, Nat.cast_sub hn] at h
  push_cast at h
  exact h


lemma gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) (hn : 20 ≤ N) :
    ((univ.filter (fun j : Fin d => hit N (a + (j.val : ℝ) / (d : ℝ)))).card : ℝ)
       ≤ 2 * (d : ℝ) / N + 1 := by
  let b : ℝ := a - (-1/(N:ℝ))
  let lo : ℝ := -(d : ℝ) * b
  let hi : ℝ := lo + 2*d/(N:ℝ)
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  have h : (univ.filter (fun j : Fin d => hit N (a + (j.val : ℝ) / (d : ℝ)))).card ≤
      (Finset.Icc ⌈lo⌉ ⌊hi⌋).card := by
    apply Finset.card_le_card_of_surjOn f
    intro j hj
    let x := b + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 2/(N:ℝ) := by
      have hh := (hit_iff hn _).mp (mem_filter.mp hj).2
      rw [show x = a + (j.val : ℝ) / (d : ℝ) - (-1/(N:ℝ)) by unfold x b; ring]
      exact hh
    let t := ⌊x⌋
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hz : (z : ℝ) = lo + (d : ℝ) * Int.fract x := by
      dsimp only [z,lo,Int.fract,t,x]
      push_cast
      rw [mul_sub (d:ℝ), mul_add (d:ℝ), mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · apply mem_Icc.mpr
      rw [Int.ceil_le,Int.le_floor,hz]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hdR.le (Int.fract_nonneg x)), ?_⟩
      unfold hi
      apply add_le_add_right
      calc
        _ ≤ (d:ℝ) * (2 / (N:ℝ)) := mul_le_mul_of_nonneg_left hx hdR.le
        _ = _ := by ring
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  rw [Int.card_Icc] at h
  refine (Nat.cast_le.mpr h).trans ?_
  by_cases hpos : 0 ≤ ⌊hi⌋ + 1 - ⌈lo⌉
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hpos]
    push_cast
    have hh := Int.floor_le hi
    unfold hi at hh
    linarith [Int.le_ceil lo]
  · rw [show (⌊hi⌋ + 1 - ⌈lo⌉).toNat = 0 by omega]
    push_cast
    positivity

lemma sum_bad (hn : 20 ≤ N) (a : ℝ) (v : ZMod p) (hv : v ≠ 0) :
    (∑ l : ZMod p, badInd N (a + ((l * v).val : ℝ) / (p : ℝ))) ≤ 2 * (p : ℝ) / N + 1 := by
  let e : ZMod p ≃ Fin p := (Equiv.mulRight₀ v hv).trans
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun j => (j.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  have hs := e.sum_comp (fun j => badInd N (a + (j.val : ℝ) / (p : ℝ)))
  change (∑ l : ZMod p, badInd N (a + ((l * v).val : ℝ) / (p : ℝ))) = _ at hs
  rw [hs]
  unfold badInd
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact gridBound a p (Fact.out : p.Prime).pos hn

def good (N : ℕ) (u : V m p) (z : Fin m → ℝ) : Finset (ZMod p) :=
  univ.filter (fun l => ∀ i, (1:ℝ)/N < min (Int.fract (X u z i l)) (1 - Int.fract (X u z i l)))

lemma countGood {u : V m p} {z : Fin m → ℝ} (hu : ∀ i, u i ≠ 0) (hn : 20 ≤ N) :
    saved N u z univ ≤ (m:ℝ) * (2*p/(N:ℝ)+1) - p + (good N u z).card := by
  have hs : (∑ i, ∑ l, B N u z i l) ≤ ∑ _ : Fin m, (2*(p:ℝ)/N + 1) :=
    sum_le_sum (fun i _ => sum_bad hn (z i) (u i) (hu i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hcov (l : ZMod p) : cover N u z univ l + (if l ∈ good N u z then (1:ℝ) else 0) = 1 := by
    have he : l ∈ good N u z ↔ ¬ ∃ i ∈ univ, B N u z i l = 1 := by
      simp [good,B,badInd,hit,lt_sub_iff_add_lt]
    simp only [he,cover]
    by_cases hm : ∃ i ∈ univ, B N u z i l = 1 <;>
      simp only [hm,not_true_eq_false,not_false_eq_true,↓reduceIte,add_zero,zero_add]
  have hcs := sum_congr (show (univ : Finset (ZMod p)) = univ from rfl) (fun l _ => hcov l)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ, ZMod.card, nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hcs
  unfold saved
  linarith only [hs,hcs]

lemma total_formula (N s n : ℕ) :
    total N s n =
      (n:ℝ)*(n-1:ℝ)/2 * (2/(N:ℝ)*(2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ)) - 1/((s:ℝ)*N)*(2/(N:ℝ)))
      - (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)/6 * (2/(N:ℝ)*(2/(N:ℝ))*(2/(N:ℝ))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at ih ⊢
    rw [sum_range_succ, ih, rate, Nat.cast_choose_two]
    push_cast
    ring

def lower (n p m s d : ℝ) : ℝ :=
  1 - (2*m/n + m/p) + 4*(d-1)/n^2 * ((s-1)/s*(m-d/2) - (d-2)/n*(m-2*d/3))

lemma estimate {u : V m p} {z : Fin m → ℝ} (hu : ∀ i, u i ≠ 0)
    (hn : 20 ≤ N) (hs : 4 ≤ s) (hp : s*N-1 < p) {r : ℕ}
    (A : Finset (Fin m)) (ha : LinearIndepOn (ZMod p) (axis u (s*N-1)) ↑A) (hc : A.card = r+1) :
    lower N p m s (r+1:ℕ) ≤ (good N u z).card / (p:ℝ) := by
  have h := (fullSavings (z := z) hu hn hs hp A ha hc).trans (countGood hu hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [le_div_iff₀ hp']
  apply le_trans (b := total N s (r+1) * p + ((m:ℝ)-((r:ℝ)+1)) * (rate N s r * p)
    - ((m:ℝ) * (2*p/(N:ℝ)+1) - p))
  · apply le_of_eq
    rw [total_formula, rate, Nat.cast_choose_two, lower]
    push_cast
    field_simp
    ring
  · linarith only [h]


lemma comparison {n p m s d : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hd : 2 ≤ d) (hd' : 2*d ≤ n) (hm : 0 ≤ m) (hm' : m ≤ 3*n/5)
    (hp : (s*n)^3 ≤ p) :
    lower n ((s*n)^3) (3*n/5) s d ≤ lower n p m s d := by
  have hfrac : m/p ≤ (3*n/5)/((s*n)^3) := by
    exact div_le_div₀ (hm.trans hm') hm' (by positivity) hp
  have hcoef : (s-1)/s - (d-2)/n ≤ 1 :=
    (sub_le_self _ (div_nonneg (by linarith) hn.le)).trans
      ((div_le_iff₀ hs).mpr (by linarith))
  have hmul : 4*(d-1)/n^2 * ((s-1)/s - (d-2)/n) ≤ 2/n := by
    calc
      _ ≤ 4*(d-1)/n^2 * 1 :=
        mul_le_mul_of_nonneg_left hcoef (div_nonneg (by linarith) (sq_nonneg _))
      _ ≤ 2/n := by field_simp; linarith
  have h := mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hm')
  unfold lower
  simp only [div_eq_mul_inv] at h ⊢
  simp only [div_eq_mul_inv] at hfrac
  linarith only [h,hfrac]

set_option maxHeartbeats 4000000 in
lemma twenty_margin (N : ℕ) (hn : 20 ≤ N) :
    (1:ℝ)/50 < lower N ((20*(N:ℝ))^3) (3*N/5) 20 ((N/8+2:ℕ):ℝ) := by
  let k := N % 8
  let t := N / 8 - 2
  have hk : k < 8 := Nat.mod_lt N (by decide)
  have ht : (0:ℝ) ≤ t := by positivity
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hz : (N:ℝ) = 8*((t:ℝ)+2)+k := by
    exact_mod_cast (show N = 8*(t+2)+k by unfold t k; omega)
  have hd : ((N/8+2:ℕ):ℝ) = (t:ℝ)+4 := by
    exact_mod_cast (show N/8+2 = t+4 by unfold t; omega)
  rw [hd,lower]
  field_simp
  rw [hz]
  interval_cases k <;> norm_num <;> linarith only [ht,sq_nonneg (t:ℝ),pow_nonneg ht 3]

set_option maxHeartbeats 3000000 in
lemma four_margin (N : ℕ) (hn : 20 ≤ N) :
    (1:ℝ)/150 < lower N ((4*(N:ℝ))^3) (3*N/5) 4 ((N/4:ℕ):ℝ) := by
  let k := N % 4
  let t := N / 4 - 5
  have hk : k < 4 := Nat.mod_lt N (by decide)
  have ht : (0:ℝ) ≤ t := by positivity
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hz : (N:ℝ) = 4*((t:ℝ)+5)+k := by
    exact_mod_cast (show N = 4*(t+5)+k by unfold t k; omega)
  have hd : ((N/4:ℕ):ℝ) = (t:ℝ)+5 := by
    exact_mod_cast (show N/4 = t+5 by unfold t; omega)
  rw [hd,lower]
  field_simp
  rw [hz]
  interval_cases k <;> norm_num <;> linarith only [ht,sq_nonneg (t:ℝ),pow_nonneg ht 3]


lemma main_bound {m p N s d : ℕ} [Fact p.Prime] {u : V m p} (z : Fin m → ℝ)
    (hu : ∀ i, u i ≠ 0) (hn : 20 ≤ N) (hp : N^2 < p)
    (hs : 4 ≤ s) (hsN : s ≤ N) (hd : 2 ≤ d) (hdm : d ≤ m)
    (hr : finrank (ZMod p) (S u (s*N-1)) ≤ m-d) :
    lower N p m s d ≤ (good N u z).card / (p:ℝ) ∧ (3 ≤ d → (s*N)^3 ≤ p) := by
  have hH : s*N-1 < p := by nlinarith [Nat.sub_le (s*N) 1]
  have hdim := (S u (s*N-1)).finrank_quotient_add_finrank
  rw [show finrank (ZMod p) (V m p) = m by simp [V]] at hdim
  obtain ⟨A,hA,ha⟩ := chooseAxis (axis_span u (s*N-1))
    (by omega : d ≤ finrank (ZMod p) (V m p ⧸ S u (s*N-1)))
  constructor
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact estimate hu hn hs hH A ha hA
  · intro hd3
    have h := boxBound ha hH (by omega)
    have hsn : 1 ≤ s*N := by nlinarith
    rwa [show s*N-1+1 = s*N by omega] at h

lemma strict_bound {m p N s d : ℕ} [Fact p.Prime] {u : V m p} (z : Fin m → ℝ)
    (hu : ∀ i, u i ≠ 0) (hn : 20 ≤ N) (hp : N^2 < p)
    (hs : 4 ≤ s) (hsN : s ≤ N) (hd : 3 ≤ d) (hdm : d ≤ m)
    (hdN : 2*d ≤ N) (hm : 5*m ≤ 3*N)
    (hr : finrank (ZMod p) (S u (s*N-1)) ≤ m-d) {c : ℝ}
    (hc : c < lower N (((s:ℝ)*N)^3) (3*N/5) s d) :
    c < (good N u z).card / (p:ℝ) := by
  obtain ⟨hb,hp'⟩ := main_bound z hu hn hp hs hsN (by omega : 2 ≤ d) hdm hr
  refine hc.trans_le (le_trans ?_ hb)
  apply comparison
  · exact_mod_cast (by omega : 0 < N)
  · exact_mod_cast (by omega : 0 < s)
  · exact_mod_cast (by omega : 2 ≤ d)
  · exact_mod_cast hdN
  · positivity
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<5), mul_comm]
    exact_mod_cast hm
  · exact_mod_cast hp' hd

end BlockBarrier
end

open BlockBarrier



theorem Conjectures.LonelyRunner.PrimeBlockShortTripleRelationRankBarrier : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (N p : ℕ) (hp : p.Prime), 20 ≤ N → N ^ 2 < p →
    haveI : Fact p.Prime := ⟨hp⟩
    let m := N - 1 - 2 * N / 5
    let W : ℕ → (Fin m → ZMod p) → Submodule (ZMod p) (Fin m → ZMod p) := fun H r =>
      Submodule.span (ZMod p) {y : Fin m → ZMod p | ∃ h : Fin m → ℤ,
        (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
        (∀ j, (h j).natAbs ≤ H) ∧
        (∑ j, (h j : ZMod p) * r j) = 0 ∧
        ∀ j, y j = (h j : ZMod p)}
    ∀ (r : Fin m → ZMod p) (θ : Fin m → ℝ), (∀ j, r j ≠ 0) →
    let good : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p =>
      ∀ j : Fin m, 1 / (N : ℝ) < ρ (θ j + ((x * r j).val : ℝ) / (p : ℝ)))
    (∀ s d₀ : ℕ, 4 ≤ s → s ≤ N → 2 ≤ d₀ → d₀ ≤ m →
      Module.finrank (ZMod p) (W (s * N - 1) r) ≤ m - d₀ →
      1 - (2 * (m : ℝ) / (N : ℝ) + (m : ℝ) / (p : ℝ)) +
        4 * ((d₀ : ℝ) - 1) / (N : ℝ) ^ 2 *
          (((s : ℝ) - 1) / (s : ℝ) * ((m : ℝ) - (d₀ : ℝ) / 2) -
            ((d₀ : ℝ) - 2) / (N : ℝ) * ((m : ℝ) - 2 * (d₀ : ℝ) / 3)) ≤
        (good.card : ℝ) / (p : ℝ)) ∧
    (Module.finrank (ZMod p) (W (20 * N - 1) r) ≤ m - (N / 8 + 2) →
      (1 : ℝ) / 50 < (good.card : ℝ) / (p : ℝ)) ∧
    (Module.finrank (ZMod p) (W (4 * N - 1) r) ≤ m - N / 4 →
      (1 : ℝ) / 150 < (good.card : ℝ) / (p : ℝ))) := by
  classical
  intro ρ N p hp hN hNp
  let _ : Fact p.Prime := ⟨hp⟩
  intro m W r θ hr good
  have hW (H : ℕ) : W H r = BlockBarrier.S r H := by
    dsimp only [W,BlockBarrier.S]
    congr 1
    ext y
    constructor
    · rintro ⟨h,hs,hb,hz,hy⟩
      exact ⟨h,funext fun j => (hy j).symm,hb,hs,hz⟩
    · rintro ⟨h,rfl,hb,hs,hz⟩
      exact ⟨h,hs,hb,hz,fun j => rfl⟩
  have hm : 5*m ≤ 3*N := by dsimp [m]; omega
  refine ⟨?_,?_,?_⟩
  · intro s d hs hsN hd hdm hw
    rw [hW] at hw
    exact (main_bound θ hr hN hNp hs hsN hd hdm hw).1
  · intro hw
    rw [hW] at hw
    apply strict_bound θ hr hN hNp (by decide : 4 ≤ 20) hN
      (by omega : 3 ≤ N/8+2) (by dsimp [m]; omega) (by omega) hm hw
    simpa only [Nat.cast_ofNat] using twenty_margin N hN
  · intro hw
    rw [hW] at hw
    apply strict_bound θ hr hN hNp (by decide : 4 ≤ 4) (by omega)
      (by omega : 3 ≤ N/4) (by dsimp [m]; omega) (by omega) hm hw
    simpa only [Nat.cast_ofNat] using four_margin N hN
