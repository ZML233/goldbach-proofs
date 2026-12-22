import Mathlib

namespace Jy06Helpers

open Finset
open scoped Classical

def shift35 (s g : ℕ) : ℕ := (g + 35 - s) % 35

lemma shift35_lt (s g : ℕ) : shift35 s g < 35 := by
  unfold shift35
  omega

lemma mod35_eq_iff_shift35 {s t g : ℕ} (hs : s < 35) (ht : t < 35) (hg : g < 35) :
    (s + t) % 35 = g ↔ t = shift35 s g := by
  unfold shift35
  omega

lemma row_def_iff {seeds : ℕ → Finset (ℕ × ℕ)} {r x : ℕ} :
    x ∈ ((Finset.range 175).filter fun u =>
      ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)) ↔
      x < 175 ∧ ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35) := by
  simp only [Finset.mem_filter, Finset.mem_range]

lemma fst_inj_on_seeds
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    {i : ℕ} (hi : i < 5) :
    Set.InjOn Prod.fst (seeds i : Set (ℕ × ℕ)) := by
  have hi5 : i ∈ Finset.range 5 := Finset.mem_range.mpr hi
  obtain ⟨hc, _, hci, _⟩ := hseeds i hi5
  exact Finset.injOn_of_card_image_eq (hci.trans hc.symm)

lemma fst_lt_35
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    {i : ℕ} (hi : i < 5) {e : ℕ × ℕ} (he : e ∈ seeds i) :
    e.1 < 35 := by
  have hi5 : i ∈ Finset.range 5 := Finset.mem_range.mpr hi
  have hsub := (hseeds i hi5).2.1
  exact Finset.mem_range.mp (hsub (Finset.mem_image_of_mem Prod.fst he))

lemma snd_lt_5
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    {i : ℕ} (hi : i < 5) {e : ℕ × ℕ} (he : e ∈ seeds i) :
    e.2 < 5 := by
  have hi5 : i ∈ Finset.range 5 := Finset.mem_range.mpr hi
  have hsub := (hseeds i hi5).2.2.2
  exact Finset.mem_range.mp (hsub (Finset.mem_image_of_mem Prod.snd he))

lemma seed_unique_at_shift
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    {i t : ℕ} (hi : i < 5) {e₁ e₂ : ℕ × ℕ} (he₁ : e₁ ∈ seeds i) (he₂ : e₂ ∈ seeds i)
    (hmod : (e₁.1 + t) % 35 = (e₂.1 + t) % 35) :
    e₁ = e₂ := by
  have h1 : e₁.1 < 35 := fst_lt_35 hseeds hi he₁
  have h2 : e₂.1 < 35 := fst_lt_35 hseeds hi he₂
  have heq1 : e₁.1 = e₂.1 := by omega
  exact fst_inj_on_seeds hseeds hi he₁ he₂ heq1

lemma orbit0_seeds_decomp
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    (hseeds0 : (seeds 0).image Prod.snd = {0, 1, 2}) :
    ∃ e₀ e₁ e₂ : ℕ × ℕ,
      e₀ ∈ seeds 0 ∧ e₁ ∈ seeds 0 ∧ e₂ ∈ seeds 0 ∧
      e₀.2 = 0 ∧ e₁.2 = 1 ∧ e₂.2 = 2 ∧
      (∀ e ∈ seeds 0, e = e₀ ∨ e = e₁ ∨ e = e₂) := by
  have hc0 : (seeds 0).card = 3 := (hseeds 0 (by decide)).1
  have hc_img : ((seeds 0).image Prod.snd).card = 3 := by
    rw [hseeds0]; decide
  have hinj : Set.InjOn Prod.snd (seeds 0 : Set (ℕ × ℕ)) :=
    Finset.injOn_of_card_image_eq (hc_img.trans hc0.symm)
  have hm0 : 0 ∈ (seeds 0).image Prod.snd := by rw [hseeds0]; decide
  have hm1 : 1 ∈ (seeds 0).image Prod.snd := by rw [hseeds0]; decide
  have hm2 : 2 ∈ (seeds 0).image Prod.snd := by rw [hseeds0]; decide
  obtain ⟨e₀, he₀, he₀2⟩ := Finset.mem_image.mp hm0
  obtain ⟨e₁, he₁, he₁2⟩ := Finset.mem_image.mp hm1
  obtain ⟨e₂, he₂, he₂2⟩ := Finset.mem_image.mp hm2
  refine ⟨e₀, e₁, e₂, he₀, he₁, he₂, he₀2, he₁2, he₂2, ?_⟩
  intro e he
  have hmem : e.2 ∈ ({0, 1, 2} : Finset ℕ) := by
    rw [← hseeds0]; exact Finset.mem_image_of_mem Prod.snd he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h1 | h2
  · left; exact hinj he he₀ (h0.trans he₀2.symm)
  · right; left; exact hinj he he₁ (h1.trans he₁2.symm)
  · right; right; exact hinj he he₂ (h2.trans he₂2.symm)

lemma row_block_disjoint
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    {g b₁ b₂ : ℕ} (hg : g < 35) (hb₁ : 1 ≤ b₁ ∧ b₁ ≤ 4) (hb₂ : 1 ≤ b₂ ∧ b₂ ≤ 4) (hne : b₁ ≠ b₂) :
    let row := fun r : ℕ => (Finset.range 175).filter fun x =>
      ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    Disjoint (row (35 * b₁ + g)) (row (35 * b₂ + g)) := by
  intro row
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [row_def_iff] at hx1 hx2
  obtain ⟨hxlt, e₁, he₁, hm1, hor1⟩ := hx1
  obtain ⟨_, e₂, he₂, hm2, hor2⟩ := hx2
  have hd1 : (35 * b₁ + g) / 35 = b₁ := by omega
  have hr1 : (35 * b₁ + g) % 35 = g := by omega
  have hd2 : (35 * b₂ + g) / 35 = b₂ := by omega
  have hr2 : (35 * b₂ + g) % 35 = g := by omega
  rw [hd1] at hor1
  rw [hr1] at hm1
  rw [hd2] at hor2
  rw [hr2] at hm2
  have he12 : e₁.2 = b₁ := hor1.resolve_left (by omega)
  have he22 : e₂.2 = b₂ := hor2.resolve_left (by omega)
  have heq : e₁ = e₂ :=
    seed_unique_at_shift hseeds (by omega) he₁ he₂ (hm1.trans hm2.symm)
  rw [heq] at he12
  exact hne (he12.symm.trans he22)

lemma row_block_subset_row0
    {seeds : ℕ → Finset (ℕ × ℕ)}
    {r : ℕ} :
    let row := fun r : ℕ => (Finset.range 175).filter fun x =>
      ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    row r ⊆ row (r % 35) := by
  intro row x hx
  rw [row_def_iff] at hx ⊢
  obtain ⟨hxlt, e, he, hm, _⟩ := hx
  have hrlt : r % 35 < 35 := Nat.mod_lt _ (by omega)
  refine ⟨hxlt, e, he, ?_, Or.inl (by omega)⟩
  have hmm : (r % 35) % 35 = r % 35 := Nat.mod_eq_of_lt hrlt
  rwa [hmm]

lemma row0_partition
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    (hno0 : ∀ i ∈ Finset.range 5, i ≠ 0 → 0 ∉ (seeds i).image Prod.snd)
    {e₀ : ℕ × ℕ} (he₀ : e₀ ∈ seeds 0) (he₀2 : e₀.2 = 0)
    (huniq0 : ∀ e ∈ seeds 0, e.2 = 0 → e = e₀)
    {g : ℕ} (hg : g < 35) :
    let row := fun r : ℕ => (Finset.range 175).filter fun x =>
      ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    let x₀ := shift35 e₀.1 g
    row g = insert x₀ ((Finset.Icc 1 4).biUnion fun b => row (35 * b + g)) ∧
      x₀ ∉ ((Finset.Icc 1 4).biUnion fun b => row (35 * b + g)) := by
  intro row x₀
  have he₀1 : e₀.1 < 35 := fst_lt_35 hseeds (by omega) he₀
  have hx₀lt : x₀ < 35 := shift35_lt e₀.1 g
  have hx₀not : x₀ ∉ ((Finset.Icc 1 4).biUnion fun b => row (35 * b + g)) := by
    rw [Finset.mem_biUnion]
    rintro ⟨b, hb, hxb⟩
    rw [Finset.mem_Icc] at hb
    rw [row_def_iff] at hxb
    obtain ⟨_, e, he, hm, hor⟩ := hxb
    have hdiv0 : x₀ / 35 = 0 := by omega
    have hmod0 : x₀ % 35 = x₀ := by omega
    have hrdiv : (35 * b + g) / 35 = b := by omega
    have hrmod : (35 * b + g) % 35 = g := by omega
    rw [hdiv0] at he
    rw [hmod0, hrmod] at hm
    rw [hrdiv] at hor
    have heb : e.2 = b := hor.resolve_left (by omega)
    have hx₀mod : (e₀.1 + x₀) % 35 = g := (mod35_eq_iff_shift35 he₀1 hx₀lt hg).mpr rfl
    have heeq : e = e₀ := seed_unique_at_shift hseeds (by omega) he he₀ (hm.trans hx₀mod.symm)
    rw [heeq, he₀2] at heb
    omega
  refine ⟨?_, hx₀not⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · intro hx
    rw [row_def_iff] at hx
    obtain ⟨hxlt, e, he, hm, _⟩ := hx
    have hgmod : g % 35 = g := by omega
    rw [hgmod] at hm
    have hi : x / 35 < 5 := by omega
    have he2lt : e.2 < 5 := snd_lt_5 hseeds hi he
    by_cases he20 : e.2 = 0
    · left
      by_cases hi0 : x / 35 = 0
      · rw [hi0] at he
        have heeq : e = e₀ := huniq0 e he he20
        rw [heeq] at hm
        have hxlt35 : x < 35 := by omega
        have hxmod : x % 35 = x := by omega
        rw [hxmod] at hm
        exact (mod35_eq_iff_shift35 he₀1 hxlt35 hg).mp hm
      · exfalso
        have hnot := hno0 (x / 35) (Finset.mem_range.mpr hi) hi0
        apply hnot
        rw [ ← he20 ]
        exact Finset.mem_image_of_mem Prod.snd he
    · right
      refine ⟨e.2, ⟨by omega, by omega⟩, ?_⟩
      rw [row_def_iff]
      have hrdiv : (35 * e.2 + g) / 35 = e.2 := by omega
      have hrmod : (35 * e.2 + g) % 35 = g := by omega
      refine ⟨hxlt, e, he, ?_, ?_⟩
      · rwa [hrmod]
      · rw [hrdiv]; exact Or.inr rfl
  · rintro (rfl | ⟨b, ⟨hb1, hb4⟩, hxb⟩)
    · rw [row_def_iff]
      have hdiv0 : x₀ / 35 = 0 := by omega
      have hmod0 : x₀ % 35 = x₀ := by omega
      have hgdiv : g / 35 = 0 := by omega
      have hgmod : g % 35 = g := by omega
      refine ⟨by omega, e₀, ?_, ?_, Or.inl hgdiv⟩
      · rwa [hdiv0]
      · rw [hmod0, hgmod]
        exact (mod35_eq_iff_shift35 he₀1 hx₀lt hg).mpr rfl
    · have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * b + g)
      have hrmod : (35 * b + g) % 35 = g := by omega
      rw [hrmod] at hsub
      exact hsub hxb

lemma not_marks_confined
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    (hno0 : ∀ i ∈ Finset.range 5, i ≠ 0 → 0 ∉ (seeds i).image Prod.snd)
    {e₀ : ℕ × ℕ} (he₀ : e₀ ∈ seeds 0) (he₀2 : e₀.2 = 0)
    (huniq0 : ∀ e ∈ seeds 0, e.2 = 0 → e = e₀)
    {D : Finset ℕ} (hD : D ∈ (Finset.range 175).powersetCard 171)
    (hfull : ∀ d : ℕ → ℝ,
      (∀ U ∈ (Finset.range 175).image (fun r =>
        ((Finset.range 175).filter fun x =>
          ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)) ∩ D),
        (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0)
    {O B : Finset ℕ} (hO : O ⊆ Finset.Icc 1 4) (hB : B ⊆ Finset.Icc 1 4)
    (hOB : ∀ i ∈ O, ∀ e ∈ seeds i, e.2 ∈ B)
    (hcard_ineq : 35 * B.card + 6 ≤ 35 * O.card) :
    False := by
  let I := Finset.range 175
  let row := fun r : ℕ => I.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  obtain ⟨hDI, hDcard⟩ := Finset.mem_powersetCard.mp hD
  let Iorb := I.filter (fun x => x / 35 ∈ O)
  have hIorb_eq : Iorb = (O ×ˢ Finset.range 35).image (fun p => 35 * p.1 + p.2) := by
    ext x
    simp only [Iorb, I, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · intro ⟨hxlt, hxO⟩
      refine ⟨(x / 35, x % 35), ⟨hxO, by omega⟩, by omega⟩
    · rintro ⟨⟨i, t⟩, ⟨hiO, ht⟩, rfl⟩
      have hi_icc := Finset.mem_Icc.mp (hO hiO)
      have hdiv : (35 * i + t) / 35 = i := by omega
      refine ⟨by omega, ?_⟩
      rwa [hdiv]
  have hinj_pair : Set.InjOn (fun p : ℕ × ℕ => 35 * p.1 + p.2)
      ((O ×ˢ Finset.range 35 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨i₁, t₁⟩ hp₁ ⟨i₂, t₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have ht1 : t₁ < 35 := Finset.mem_range.mp hp₁.2
    have ht2 : t₂ < 35 := Finset.mem_range.mp hp₂.2
    dsimp at heq
    ext <;> dsimp <;> omega
  have hIorb_card : Iorb.card = 35 * O.card := by
    rw [hIorb_eq, Finset.card_image_of_injOn hinj_pair, Finset.card_product, Finset.card_range]
    ring
  let Dorb := D.filter (fun x => x / 35 ∈ O)
  have hIorb_sdiff_sub : Iorb \ Dorb ⊆ I \ D := by
    intro x hx
    simp only [Iorb, Dorb, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, fun hxD => hx.2 ⟨hxD, hx.1.2⟩⟩
  have hDorb_sub_Iorb : Dorb ⊆ Iorb := by
    intro x hx
    simp only [Dorb, Iorb, Finset.mem_filter] at hx ⊢
    exact ⟨hDI hx.1, hx.2⟩
  have hID_card : (I \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset hDI, Finset.card_range, hDcard]
  have hDorb_card : 35 * B.card + 2 ≤ Dorb.card := by
    have h1 : (Iorb \ Dorb).card ≤ 4 := hID_card ▸ Finset.card_le_card hIorb_sdiff_sub
    have h2 : (Iorb \ Dorb).card + Dorb.card = Iorb.card := by
      rw [Finset.card_sdiff_of_subset hDorb_sub_Iorb]
      have := Finset.card_le_card hDorb_sub_Iorb
      omega
    omega
  let RB := B ×ˢ Finset.range 35
  have hRB_card : RB.card = 35 * B.card := by
    rw [Finset.card_product, Finset.card_range]; ring
  let L : (Dorb → ℝ) →ₗ[ℝ] ℝ × (RB → ℝ) :=
    { toFun := fun f =>
        (∑ x : Dorb, f x,
         fun p => ∑ x ∈ Dorb.attach.filter (fun x => x.1 ∈ row (35 * p.1.1 + p.1.2)), f x)
      map_add' := by
        intro f g
        ext
        · simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        ext
        · simp [Finset.mul_sum]
        · simp [Finset.mul_sum] }
  have hfinrank : Module.finrank ℝ (ℝ × (RB → ℝ)) < Module.finrank ℝ (Dorb → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi]
    simp only [Fintype.card_coe, hRB_card]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfinrank
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hf0 : L f = 0 := LinearMap.mem_ker.mp hf_mem
  have hf_sum0 : (∑ x : Dorb, f x) = 0 := congrArg Prod.fst hf0
  have hf_row0 : ∀ p : RB,
      (∑ x ∈ Dorb.attach.filter (fun x => x.1 ∈ row (35 * p.1.1 + p.1.2)), f x) = 0 :=
    fun p => congrFun (congrArg Prod.snd hf0) p
  have hex_x0 : ∃ x₀ : Dorb, f x₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, Decidable.not_not] at hall
    exact hf_ne (funext hall)
  obtain ⟨x₀, hx₀_ne⟩ := hex_x0
  let d : ℕ → ℝ := fun x => if h : x ∈ Dorb then f ⟨x, h⟩ else 0
  have hd_outside : ∀ x ∈ D, x ∉ Dorb → d x = 0 := by
    intro x _ hxnot; simp [d, hxnot]
  have hDorb_sub_D : Dorb ⊆ D := Finset.filter_subset _ _
  have hsum_sub_eq : ∀ S ⊆ D,
      (∑ x ∈ S, d x) = ∑ x ∈ Dorb.attach.filter (fun x => x.1 ∈ S), f x := by
    intro S hSD
    have h1 : (∑ x ∈ S, d x) = ∑ x ∈ Dorb.filter (fun x => x ∈ S), d x := by
      have hsub : Dorb.filter (fun x => x ∈ S) ⊆ S := fun x hx => (Finset.mem_filter.mp hx).2
      refine (Finset.sum_subset hsub ?_).symm
      intro x hxS hxnot
      have hxnotDorb : x ∉ Dorb := fun h => hxnot (Finset.mem_filter.mpr ⟨h, hxS⟩)
      simp [d, hxnotDorb]
    rw [h1, ← Finset.sum_attach (Dorb.filter (fun x => x ∈ S))]
    refine Finset.sum_bij (fun a _ => ⟨a.1, (Finset.mem_filter.mp a.2).1⟩) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp a.2).2⟩
    · intro a₁ _ a₂ _ heq
      have hval : a₁.1 = a₂.1 := congrArg (Subtype.val : Dorb → ℕ) heq
      exact Subtype.ext hval
    · intro b hb
      have hbS : b.1 ∈ S := (Finset.mem_filter.mp hb).2
      exact ⟨⟨b.1, Finset.mem_filter.mpr ⟨b.2, hbS⟩⟩, Finset.mem_attach _ _, by ext; rfl⟩
    · intro a _
      have haDorb : a.1 ∈ Dorb := (Finset.mem_filter.mp a.2).1
      simp [d, haDorb]
  have hd_D_zero : (∑ x ∈ D, d x) = 0 := by
    rw [hsum_sub_eq D Subset.rfl]
    have hfilt : Dorb.attach.filter (fun x => x.1 ∈ D) = Dorb.attach := by
      ext a; simp [hDorb_sub_D a.2]
    rw [hfilt]
    exact hf_sum0
  have hrow_block_zero : ∀ b ∈ Finset.Icc 1 4, ∀ g < 35,
      (∑ x ∈ row (35 * b + g) ∩ D, d x) = 0 := by
    intro b hb g hg
    rw [hsum_sub_eq (row (35 * b + g) ∩ D) Finset.inter_subset_right]
    have hfilt_eq : Dorb.attach.filter (fun x => x.1 ∈ row (35 * b + g) ∩ D) =
        Dorb.attach.filter (fun x => x.1 ∈ row (35 * b + g)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hDorb_sub_D a.2⟩⟩
    rw [hfilt_eq]
    by_cases hbB : b ∈ B
    · exact hf_row0 ⟨(b, g), Finset.mem_product.mpr ⟨hbB, Finset.mem_range.mpr hg⟩⟩
    · apply Finset.sum_eq_zero
      intro a ha
      exfalso
      have harow : a.1 ∈ row (35 * b + g) := (Finset.mem_filter.mp ha).2
      have haO : a.1 / 35 ∈ O := (Finset.mem_filter.mp a.2).2
      rw [row_def_iff] at harow
      obtain ⟨_, e, he, _, hor⟩ := harow
      rw [Finset.mem_Icc] at hb
      have hrdiv : (35 * b + g) / 35 = b := by omega
      rw [hrdiv] at hor
      have heb : e.2 = b := hor.resolve_left (by omega)
      have heB : e.2 ∈ B := hOB (a.1 / 35) haO e he
      rw [heb] at heB
      exact hbB heB
  have hrow_all_zero : ∀ r ∈ I, (∑ x ∈ row r ∩ D, d x) = 0 := by
    intro r hr
    have hrlt : r < 175 := Finset.mem_range.mp hr
    let b := r / 35
    let g := r % 35
    have hg : g < 35 := Nat.mod_lt _ (by omega)
    have hreq : r = 35 * b + g := by omega
    by_cases hb0 : b = 0
    · have hrg : r = g := by omega
      rw [hrg]
      obtain ⟨hpart, hx₀not⟩ := row0_partition hseeds hno0 he₀ he₀2 huniq0 hg
      let U_union := (Finset.Icc 1 4).biUnion (fun b' => row (35 * b' + g))
      have hpart' : row g = insert (shift35 e₀.1 g) U_union := hpart
      have hx₀not' : shift35 e₀.1 g ∉ U_union := hx₀not
      have hx₀_not_Dorb : shift35 e₀.1 g ∉ Dorb := by
        intro hmem
        have hOmem := (Finset.mem_filter.mp hmem).2
        have hlt35 : shift35 e₀.1 g < 35 := shift35_lt e₀.1 g
        have hdiv0 : shift35 e₀.1 g / 35 = 0 := by omega
        rw [hdiv0] at hOmem
        have := Finset.mem_Icc.mp (hO hOmem)
        omega
      have hsum_ins : (∑ x ∈ row g ∩ D, d x) = ∑ x ∈ U_union ∩ D, d x := by
        rw [hpart']
        by_cases hx₀D : shift35 e₀.1 g ∈ D
        · have hins_eq : insert (shift35 e₀.1 g) U_union ∩ D =
              insert (shift35 e₀.1 g) (U_union ∩ D) := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, huD⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hu, huD⟩
            · rintro (rfl | ⟨hu, huD⟩)
              · exact ⟨Or.inl rfl, hx₀D⟩
              · exact ⟨Or.inr hu, huD⟩
          have hxnot_inter : shift35 e₀.1 g ∉ U_union ∩ D :=
            fun h => hx₀not' (Finset.mem_inter.mp h).1
          rw [hins_eq, Finset.sum_insert hxnot_inter]
          have hd0 : d (shift35 e₀.1 g) = 0 := by simp [d, hx₀_not_Dorb]
          linarith
        · have hins_eq : insert (shift35 e₀.1 g) U_union ∩ D = U_union ∩ D := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, huD⟩
              · exact False.elim (hx₀D huD)
              · exact ⟨hu, huD⟩
            · rintro ⟨hu, huD⟩
              exact ⟨Or.inr hu, huD⟩
          rw [hins_eq]
      rw [hsum_ins]
      have hbi_inter : U_union ∩ D = (Finset.Icc 1 4).biUnion (fun b' => row (35 * b' + g) ∩ D) := by
        ext u; simp only [U_union, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨a, ha, hu⟩, huD⟩ => ⟨a, ha, hu, huD⟩,
               fun ⟨a, ha, hu, huD⟩ => ⟨⟨a, ha, hu⟩, huD⟩⟩
      rw [hbi_inter, Finset.sum_biUnion]
      · exact Finset.sum_eq_zero (fun b' hb' => hrow_block_zero b' hb' g hg)
      · intro b₁ hb₁ b₂ hb₂ hne
        rw [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
        exact (row_block_disjoint hseeds hg hb₁ hb₂ hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
    · have hb_icc : b ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hreq]
      exact hrow_block_zero b hb_icc g hg
  have hsigned_all : ∀ U ∈ I.image (fun r => row r ∩ D),
      (∑ x ∈ D, if x ∈ U then -d x else d x) = 0 := by
    intro U hU
    obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp hU
    have hsub : row r ∩ D ⊆ D := Finset.inter_subset_right
    have hsplit : (∑ x ∈ D, if x ∈ row r ∩ D then -d x else d x) +
        2 * (∑ x ∈ row r ∩ D, d x) = ∑ x ∈ D, d x := by
      have h2 : 2 * (∑ x ∈ row r ∩ D, d x) =
          ∑ x ∈ D, if x ∈ row r ∩ D then 2 * d x else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfeq : D.filter (fun x => x ∈ row r ∩ D) = row r ∩ D := by
          ext u; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
        rw [hfeq]
      rw [h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    linarith [hrow_all_zero r hrI, hd_D_zero]
  have hx₀D : x₀.1 ∈ D := hDorb_sub_D x₀.2
  have hdx₀0 : d x₀.1 = 0 := hfull d hsigned_all x₀.1 hx₀D
  simp [d, x₀.2] at hdx₀0
  exact hx₀_ne hdx₀0

lemma card_filter_shift_bad_le_four
    {bad : Finset ℕ} (hbad : bad.card = 4) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (Finset.range 35 : Set ℕ)) :
    ((Finset.range 35).filter (fun t => f t ∈ bad)).card ≤ 4 := by
  let S := (Finset.range 35).filter (fun t => f t ∈ bad)
  have hinjS : Set.InjOn f (S : Set ℕ) := hinj.mono (Finset.filter_subset _ _)
  have hsub : S.image f ⊆ bad := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp ht).2
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinjS).symm
    _ ≤ bad.card := Finset.card_le_card hsub
    _ = 4 := hbad

lemma not_three_in_card_le_two {S : Finset ℕ} (hS : S.card ≤ 2)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) : c ∉ S := by
  intro hc
  have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hle := Finset.card_le_card hsub
  omega

lemma mark_unique_among_positive_orbits
    {seeds : ℕ → Finset (ℕ × ℕ)}
    (hseeds : ∀ i ∈ Finset.range 5, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ Finset.range 35 ∧
      ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ Finset.range 5)
    (hline2 : ∀ x ∈ Finset.range 175, ∀ y ∈ Finset.range 175, x ≠ y →
      (((Finset.range 175).filter fun r =>
          x ∈ (Finset.range 175).filter fun u =>
            ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)) ∩
       ((Finset.range 175).filter fun r =>
          y ∈ (Finset.range 175).filter fun u =>
            ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35))).card ≤ 2)
    (hnoK4 : ¬ ∃ W ∈ (Finset.range 35).powersetCard 4, ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      (((Finset.range 175).filter fun u =>
          ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = i % 35 ∧ (i / 35 = 0 ∨ e.2 = i / 35)) ∩
       ((Finset.range 175).filter fun u =>
          ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = j % 35 ∧ (j / 35 = 0 ∨ e.2 = j / 35))).Nonempty)
    {e₀ ea eb : ℕ × ℕ}
    (he₀ : e₀ ∈ seeds 0) (hea : ea ∈ seeds 0) (heb : eb ∈ seeds 0)
    (he₀2 : e₀.2 = 0)
    (hall0 : ∀ e ∈ seeds 0, e = e₀ ∨ e = ea ∨ e = eb)
    {ba bb : ℕ} (hba : ba = 1 ∨ ba = 2) (hbb : bb = 1 ∨ bb = 2) (hbne : ba ≠ bb)
    (hea2 : ea.2 = ba) (heb2 : eb.2 = bb)
    {D : Finset ℕ} (hD : D ∈ (Finset.range 175).powersetCard 171)
    (htest3 : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (((Finset.range 175).image fun r =>
        ((Finset.range 175).filter fun u =>
          ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)) ∩ D).filter
        fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card)
    {i₁ i₂ i₃ : ℕ} {p₁ p₂ q : ℕ × ℕ}
    (hi₁ : 1 ≤ i₁ ∧ i₁ ≤ 4) (hi₂ : 1 ≤ i₂ ∧ i₂ ≤ 4) (hi₃ : 1 ≤ i₃ ∧ i₃ ≤ 4)
    (hp₁ : p₁ ∈ seeds i₁) (hp₂ : p₂ ∈ seeds i₂) (hq : q ∈ seeds i₃)
    (hp₁2 : p₁.2 = ba) (hp₂2 : p₂.2 = ba) (hq2 : q.2 = bb) :
    (i₁, p₁) = (i₂, p₂) := by
  by_contra hpair_ne
  let I := Finset.range 175
  let row := fun r : ℕ => I.filter fun u =>
    ∃ e ∈ seeds (u / 35), (e.1 + u % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  let line := fun x : ℕ => I.filter fun r => x ∈ row r
  let H := I.image fun r => row r ∩ D
  obtain ⟨hDI, hDcard⟩ := Finset.mem_powersetCard.mp hD
  have hbad_card : (I \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset hDI, Finset.card_range, hDcard]
  have he₀1 : e₀.1 < 35 := fst_lt_35 hseeds (by omega) he₀
  have hea1 : ea.1 < 35 := fst_lt_35 hseeds (by omega) hea
  have heb1 : eb.1 < 35 := fst_lt_35 hseeds (by omega) heb
  have hp₁1 : p₁.1 < 35 := fst_lt_35 hseeds (by omega) hp₁
  have hp₂1 : p₂.1 < 35 := fst_lt_35 hseeds (by omega) hp₂
  have hq1 : q.1 < 35 := fst_lt_35 hseeds (by omega) hq
  let fx : ℕ → ℕ := fun t => t
  let fy₁ : ℕ → ℕ := fun t => 35 * i₁ + shift35 p₁.1 ((ea.1 + t) % 35)
  let fy₂ : ℕ → ℕ := fun t => 35 * i₂ + shift35 p₂.1 ((ea.1 + t) % 35)
  let fz : ℕ → ℕ := fun t => 35 * i₃ + shift35 q.1 ((eb.1 + t) % 35)
  have hinj_fx : Set.InjOn fx (Finset.range 35 : Set ℕ) := fun _ _ _ _ h => h
  have hinj_fy₁ : Set.InjOn fy₁ (Finset.range 35 : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1 : t₁ < 35 := Finset.mem_range.mp ht₁
    have ht2 : t₂ < 35 := Finset.mem_range.mp ht₂
    dsimp [fy₁, shift35] at heq
    omega
  have hinj_fy₂ : Set.InjOn fy₂ (Finset.range 35 : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1 : t₁ < 35 := Finset.mem_range.mp ht₁
    have ht2 : t₂ < 35 := Finset.mem_range.mp ht₂
    dsimp [fy₂, shift35] at heq
    omega
  have hinj_fz : Set.InjOn fz (Finset.range 35 : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1 : t₁ < 35 := Finset.mem_range.mp ht₁
    have ht2 : t₂ < 35 := Finset.mem_range.mp ht₂
    dsimp [fz, shift35] at heq
    omega
  let B0 := (Finset.range 35).filter (fun t => fx t ∈ I \ D)
  let B1 := (Finset.range 35).filter (fun t => fy₁ t ∈ I \ D)
  let B2 := (Finset.range 35).filter (fun t => fy₂ t ∈ I \ D)
  let B3 := (Finset.range 35).filter (fun t => fz t ∈ I \ D)
  have hB0 : B0.card ≤ 4 := card_filter_shift_bad_le_four hbad_card fx hinj_fx
  have hB1 : B1.card ≤ 4 := card_filter_shift_bad_le_four hbad_card fy₁ hinj_fy₁
  have hB2 : B2.card ≤ 4 := card_filter_shift_bad_le_four hbad_card fy₂ hinj_fy₂
  have hB3 : B3.card ≤ 4 := card_filter_shift_bad_le_four hbad_card fz hinj_fz
  have hU_le : (B0 ∪ B1 ∪ B2 ∪ B3).card ≤ 16 := by
    have h1 := Finset.card_union_le (B0 ∪ B1 ∪ B2) B3
    have h2 := Finset.card_union_le (B0 ∪ B1) B2
    have h3 := Finset.card_union_le B0 B1
    omega
  have hgood_pos : 0 < ((Finset.range 35) \ (B0 ∪ B1 ∪ B2 ∪ B3)).card := by
    have hsub : B0 ∪ B1 ∪ B2 ∪ B3 ⊆ Finset.range 35 := by
      intro u hu
      simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter] at hu
      rcases hu with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  obtain ⟨t, ht_sdiff⟩ := Finset.card_pos.mp hgood_pos
  rw [Finset.mem_sdiff] at ht_sdiff
  have ht35 : t < 35 := Finset.mem_range.mp ht_sdiff.1
  have ht_not : t ∉ B0 ∪ B1 ∪ B2 ∪ B3 := ht_sdiff.2
  simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter, ht_sdiff.1, true_and, not_or] at ht_not
  let x := fx t
  let y₁ := fy₁ t
  let y₂ := fy₂ t
  let z := fz t
  have hxI : x ∈ I := Finset.mem_range.mpr (by dsimp [x, fx]; omega)
  have hy₁I : y₁ ∈ I := Finset.mem_range.mpr (by dsimp [y₁, fy₁]; have := shift35_lt p₁.1 ((ea.1 + t) % 35); omega)
  have hy₂I : y₂ ∈ I := Finset.mem_range.mpr (by dsimp [y₂, fy₂]; have := shift35_lt p₂.1 ((ea.1 + t) % 35); omega)
  have hzI : z ∈ I := Finset.mem_range.mpr (by dsimp [z, fz]; have := shift35_lt q.1 ((eb.1 + t) % 35); omega)
  have hxD : x ∈ D := by
    by_contra hnot; exact ht_not.1.1.1 (Finset.mem_sdiff.mpr ⟨hxI, hnot⟩)
  have hy₁D : y₁ ∈ D := by
    by_contra hnot; exact ht_not.1.1.2 (Finset.mem_sdiff.mpr ⟨hy₁I, hnot⟩)
  have hy₂D : y₂ ∈ D := by
    by_contra hnot; exact ht_not.1.2 (Finset.mem_sdiff.mpr ⟨hy₂I, hnot⟩)
  have hzD : z ∈ D := by
    by_contra hnot; exact ht_not.2 (Finset.mem_sdiff.mpr ⟨hzI, hnot⟩)
  let g₀ := (e₀.1 + t) % 35
  let ga := (ea.1 + t) % 35
  let gb := (eb.1 + t) % 35
  have hg₀ : g₀ < 35 := Nat.mod_lt _ (by omega)
  have hga : ga < 35 := Nat.mod_lt _ (by omega)
  have hgb : gb < 35 := Nat.mod_lt _ (by omega)
  have hba_bounds : 1 ≤ ba ∧ ba ≤ 2 := by rcases hba with rfl | rfl <;> omega
  have hbb_bounds : 1 ≤ bb ∧ bb ≤ 2 := by rcases hbb with rfl | rfl <;> omega
  have h0a_ne : g₀ ≠ ga := by
    intro heq
    have h := seed_unique_at_shift hseeds (by omega) he₀ hea heq
    rw [h, hea2] at he₀2
    omega
  have h0b_ne : g₀ ≠ gb := by
    intro heq
    have h := seed_unique_at_shift hseeds (by omega) he₀ heb heq
    rw [h, heb2] at he₀2
    omega
  have hab_ne : ga ≠ gb := by
    intro heq
    have h := seed_unique_at_shift hseeds (by omega) hea heb heq
    have h2 : ba = bb := hea2.symm.trans (h ▸ heb2)
    exact hbne h2
  have hy₁_def : y₁ = 35 * i₁ + shift35 p₁.1 ga := rfl
  have hy₂_def : y₂ = 35 * i₂ + shift35 p₂.1 ga := rfl
  have hz_def : z = 35 * i₃ + shift35 q.1 gb := rfl
  have hy1_ne_y2 : y₁ ≠ y₂ := by
    intro heq
    have hs1 := shift35_lt p₁.1 ga
    have hs2 := shift35_lt p₂.1 ga
    have hdiv1 : y₁ / 35 = i₁ := by rw [hy₁_def]; omega
    have hdiv2 : y₂ / 35 = i₂ := by rw [hy₂_def]; omega
    have hi_eq : i₁ = i₂ := by omega
    subst hi_eq
    have hmod1 : y₁ % 35 = shift35 p₁.1 ga := by rw [hy₁_def]; omega
    have hmod2 : y₂ % 35 = shift35 p₂.1 ga := by rw [hy₂_def]; omega
    have hs_eq : shift35 p₁.1 ga = shift35 p₂.1 ga := by omega
    have hm1 : (p₁.1 + shift35 p₁.1 ga) % 35 = ga :=
      (mod35_eq_iff_shift35 hp₁1 hs1 hga).mpr rfl
    have hm2 : (p₂.1 + shift35 p₂.1 ga) % 35 = ga :=
      (mod35_eq_iff_shift35 hp₂1 hs2 hga).mpr rfl
    rw [hs_eq] at hm1
    have hp_eq : p₁ = p₂ := seed_unique_at_shift hseeds (by omega) hp₁ hp₂ (hm1.trans hm2.symm)
    exact hpair_ne (Prod.ext rfl hp_eq)
  have hx_ne_y₁ : x ≠ y₁ := by
    rw [hy₁_def]; dsimp [x, fx]; have := shift35_lt p₁.1 ga; omega
  have hx_ne_y₂ : x ≠ y₂ := by
    rw [hy₂_def]; dsimp [x, fx]; have := shift35_lt p₂.1 ga; omega
  have hx_ne_z : x ≠ z := by
    rw [hz_def]; dsimp [x, fx]; have := shift35_lt q.1 gb; omega
  have hr_ga_I : ga ∈ I := Finset.mem_range.mpr (by omega)
  have hr_gb_I : gb ∈ I := Finset.mem_range.mpr (by omega)
  have hr_bga_I : 35 * ba + ga ∈ I := Finset.mem_range.mpr (by omega)
  have hr_bgb_I : 35 * bb + gb ∈ I := Finset.mem_range.mpr (by omega)
  have hx_bga : x ∈ row (35 * ba + ga) := by
    rw [row_def_iff]
    have hxdiv : x / 35 = 0 := by dsimp [x, fx]; omega
    have hxmod : x % 35 = t := by dsimp [x, fx]; omega
    refine ⟨by dsimp [x, fx]; omega, ea, by rwa [hxdiv], ?_, ?_⟩
    · rw [hxmod]; dsimp [ga]; omega
    · right; rw [hea2]; omega
  have hx_ga : x ∈ row ga := by
    have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * ba + ga)
    have hm : (35 * ba + ga) % 35 = ga := by omega
    rw [hm] at hsub; exact hsub hx_bga
  have hx_bgb : x ∈ row (35 * bb + gb) := by
    rw [row_def_iff]
    have hxdiv : x / 35 = 0 := by dsimp [x, fx]; omega
    have hxmod : x % 35 = t := by dsimp [x, fx]; omega
    refine ⟨by dsimp [x, fx]; omega, eb, by rwa [hxdiv], ?_, ?_⟩
    · rw [hxmod]; dsimp [gb]; omega
    · right; rw [heb2]; omega
  have hx_gb : x ∈ row gb := by
    have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * bb + gb)
    have hm : (35 * bb + gb) % 35 = gb := by omega
    rw [hm] at hsub; exact hsub hx_bgb
  have hx_only : ∀ r ∈ I, x ∈ row r →
      r = g₀ ∨ r = ga ∨ r = gb ∨ r = 35 * ba + ga ∨ r = 35 * bb + gb := by
    intro r hrI hxr
    have hrlt : r < 175 := Finset.mem_range.mp hrI
    rw [row_def_iff] at hxr
    obtain ⟨_, e, he, hrmod, hror⟩ := hxr
    have hxdiv : x / 35 = 0 := by dsimp [x, fx]; omega
    have hxmod : x % 35 = t := by dsimp [x, fx]; omega
    rw [hxdiv] at he
    rw [hxmod] at hrmod
    rcases hall0 e he with rfl | rfl | rfl
    · rw [he₀2] at hror
      left; dsimp [g₀]; omega
    · rw [hea2] at hror
      rcases hror with hr0 | hrba
      · right; left; dsimp [ga]; omega
      · right; right; right; left; dsimp [ga]; omega
    · rw [heb2] at hror
      rcases hror with hr0 | hrbb
      · right; right; left; dsimp [gb]; omega
      · right; right; right; right; dsimp [gb]; omega
  have hy₁_bga : y₁ ∈ row (35 * ba + ga) := by
    rw [row_def_iff]
    have hs := shift35_lt p₁.1 ga
    have hdiv : y₁ / 35 = i₁ := by rw [hy₁_def]; omega
    have hmod : y₁ % 35 = shift35 p₁.1 ga := by rw [hy₁_def]; omega
    refine ⟨Finset.mem_range.mp hy₁I, p₁, by rwa [hdiv], ?_, ?_⟩
    · rw [hmod]
      have hm1 := (mod35_eq_iff_shift35 hp₁1 hs hga).mpr rfl
      have hm2 : (35 * ba + ga) % 35 = ga := by omega
      rw [hm2]; exact hm1
    · right; rw [hp₁2]; omega
  have hy₁_ga : y₁ ∈ row ga := by
    have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * ba + ga)
    have hm : (35 * ba + ga) % 35 = ga := by omega
    rw [hm] at hsub; exact hsub hy₁_bga
  have hy₂_bga : y₂ ∈ row (35 * ba + ga) := by
    rw [row_def_iff]
    have hs := shift35_lt p₂.1 ga
    have hdiv : y₂ / 35 = i₂ := by rw [hy₂_def]; omega
    have hmod : y₂ % 35 = shift35 p₂.1 ga := by rw [hy₂_def]; omega
    refine ⟨Finset.mem_range.mp hy₂I, p₂, by rwa [hdiv], ?_, ?_⟩
    · rw [hmod]
      have hm1 := (mod35_eq_iff_shift35 hp₂1 hs hga).mpr rfl
      have hm2 : (35 * ba + ga) % 35 = ga := by omega
      rw [hm2]; exact hm1
    · right; rw [hp₂2]; omega
  have hy₂_ga : y₂ ∈ row ga := by
    have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * ba + ga)
    have hm : (35 * ba + ga) % 35 = ga := by omega
    rw [hm] at hsub; exact hsub hy₂_bga
  have hz_bgb : z ∈ row (35 * bb + gb) := by
    rw [row_def_iff]
    have hs := shift35_lt q.1 gb
    have hdiv : z / 35 = i₃ := by rw [hz_def]; omega
    have hmod : z % 35 = shift35 q.1 gb := by rw [hz_def]; omega
    refine ⟨Finset.mem_range.mp hzI, q, by rwa [hdiv], ?_, ?_⟩
    · rw [hmod]
      have hm1 := (mod35_eq_iff_shift35 hq1 hs hgb).mpr rfl
      have hm2 : (35 * bb + gb) % 35 = gb := by omega
      rw [hm2]; exact hm1
    · right; rw [hq2]; omega
  have hz_gb : z ∈ row gb := by
    have hsub := row_block_subset_row0 (seeds := seeds) (r := 35 * bb + gb)
    have hm : (35 * bb + gb) % 35 = gb := by omega
    rw [hm] at hsub; exact hsub hz_bgb
  have hy₁_not_gb : y₁ ∉ row gb := by
    intro hygb
    have hnot := not_three_in_card_le_two (hline2 x hxI y₁ hy₁I hx_ne_y₁)
      (a := ga) (b := 35 * ba + ga) (c := gb)
      (by omega) hab_ne (by omega)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_ga_I, hx_ga⟩, Finset.mem_filter.mpr ⟨hr_ga_I, hy₁_ga⟩⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_bga_I, hx_bga⟩, Finset.mem_filter.mpr ⟨hr_bga_I, hy₁_bga⟩⟩)
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_gb_I, hx_gb⟩, Finset.mem_filter.mpr ⟨hr_gb_I, hygb⟩⟩)
  have hy₂_not_gb : y₂ ∉ row gb := by
    intro hygb
    have hnot := not_three_in_card_le_two (hline2 x hxI y₂ hy₂I hx_ne_y₂)
      (a := ga) (b := 35 * ba + ga) (c := gb)
      (by omega) hab_ne (by omega)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_ga_I, hx_ga⟩, Finset.mem_filter.mpr ⟨hr_ga_I, hy₂_ga⟩⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_bga_I, hx_bga⟩, Finset.mem_filter.mpr ⟨hr_bga_I, hy₂_bga⟩⟩)
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_gb_I, hx_gb⟩, Finset.mem_filter.mpr ⟨hr_gb_I, hygb⟩⟩)
  have hz_not_ga : z ∉ row ga := by
    intro hzga
    have hnot := not_three_in_card_le_two (hline2 x hxI z hzI hx_ne_z)
      (a := gb) (b := 35 * bb + gb) (c := ga)
      (by omega) hab_ne.symm (by omega)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_gb_I, hx_gb⟩, Finset.mem_filter.mpr ⟨hr_gb_I, hz_gb⟩⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_bgb_I, hx_bgb⟩, Finset.mem_filter.mpr ⟨hr_bgb_I, hz_bgb⟩⟩)
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_ga_I, hx_ga⟩, Finset.mem_filter.mpr ⟨hr_ga_I, hzga⟩⟩)
  have hy₁_ne_z : y₁ ≠ z := fun h => hy₁_not_gb (h ▸ hz_gb)
  have hy₂_ne_z : y₂ ≠ z := fun h => hy₂_not_gb (h ▸ hz_gb)
  have hfind_common : ∀ y ∈ D, x ≠ y → y ≠ z → y ∈ row ga → y ∈ row (35 * ba + ga) → y ∉ row gb →
      ∃ h < 35, h ≠ ga ∧ h ≠ gb ∧ y ∈ row h ∧ z ∈ row h := by
    intro y hyD hxy hyz hyga hybga hynotgb
    let F := H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)
    have hF2 : 2 ≤ F.card := htest3 x hxD y hyD z hzD hxy hx_ne_z hyz
    have hnot_sub : ¬ (F ⊆ ({row g₀ ∩ D} : Finset (Finset ℕ))) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨U, hUF, hUne⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_singleton] at hUne
    obtain ⟨hUH, hsep_y, hsep_z⟩ := Finset.mem_filter.mp hUF
    obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp hUH
    have hx_not_U : x ∉ row r ∩ D := by
      intro hxU
      have hxr : x ∈ row r := (Finset.mem_inter.mp hxU).1
      rcases hx_only r hrI hxr with rfl | rfl | rfl | rfl | rfl
      · exact hUne rfl
      · have hyU : y ∈ row ga ∩ D := Finset.mem_inter.mpr ⟨hyga, hyD⟩
        exact (hsep_y.mp hxU) hyU
      · have hzU : z ∈ row gb ∩ D := Finset.mem_inter.mpr ⟨hz_gb, hzD⟩
        exact (hsep_z.mp hxU) hzU
      · have hyU : y ∈ row (35 * ba + ga) ∩ D := Finset.mem_inter.mpr ⟨hybga, hyD⟩
        exact (hsep_y.mp hxU) hyU
      · have hzU : z ∈ row (35 * bb + gb) ∩ D := Finset.mem_inter.mpr ⟨hz_bgb, hzD⟩
        exact (hsep_z.mp hxU) hzU
    have hyU : y ∈ row r ∩ D := Decidable.byContradiction (fun h => hx_not_U (hsep_y.mpr h))
    have hzU : z ∈ row r ∩ D := Decidable.byContradiction (fun h => hx_not_U (hsep_z.mpr h))
    let h := r % 35
    have hh35 : h < 35 := Nat.mod_lt _ (by omega)
    have hsub0 := row_block_subset_row0 (seeds := seeds) (r := r)
    have hyh : y ∈ row h := hsub0 (Finset.mem_inter.mp hyU).1
    have hzh : z ∈ row h := hsub0 (Finset.mem_inter.mp hzU).1
    refine ⟨h, hh35, ?_, ?_, hyh, hzh⟩
    · intro hheq; exact hz_not_ga (hheq ▸ hzh)
    · intro hheq; exact hynotgb (hheq ▸ hyh)
  obtain ⟨h₁, hh₁35, hh₁_ga, hh₁_gb, hy₁_h₁, hz_h₁⟩ :=
    hfind_common y₁ hy₁D hx_ne_y₁ hy₁_ne_z hy₁_ga hy₁_bga hy₁_not_gb
  obtain ⟨h₂, hh₂35, hh₂_ga, hh₂_gb, hy₂_h₂, hz_h₂⟩ :=
    hfind_common y₂ hy₂D hx_ne_y₂ hy₂_ne_z hy₂_ga hy₂_bga hy₂_not_gb
  have hh₁_ne_h₂ : h₁ ≠ h₂ := by
    intro hheq
    subst hheq
    have hr_h₁_I : h₁ ∈ I := Finset.mem_range.mpr (by omega)
    have hnot := not_three_in_card_le_two (hline2 y₁ hy₁I y₂ hy₂I hy1_ne_y2)
      (a := ga) (b := 35 * ba + ga) (c := h₁)
      (by omega) hh₁_ga.symm (by omega)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_ga_I, hy₁_ga⟩, Finset.mem_filter.mpr ⟨hr_ga_I, hy₂_ga⟩⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_bga_I, hy₁_bga⟩, Finset.mem_filter.mpr ⟨hr_bga_I, hy₂_bga⟩⟩)
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_h₁_I, hy₁_h₁⟩, Finset.mem_filter.mpr ⟨hr_h₁_I, hy₂_h₂⟩⟩)
  let W₄ : Finset ℕ := {ga, gb, h₁, h₂}
  have hW₄_mem : W₄ ∈ (Finset.range 35).powersetCard 4 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [W₄, Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    · dsimp [W₄]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hh₁_ne_h₂]
      · simp [hh₁_gb.symm, hh₂_gb.symm]
      · simp [hab_ne, hh₁_ga.symm, hh₂_ga.symm]
  apply hnoK4
  refine ⟨W₄, hW₄_mem, ?_⟩
  intro u hu v hv huv
  simp only [W₄, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · exact False.elim (huv rfl)
  · exact ⟨x, Finset.mem_inter.mpr ⟨hx_ga, hx_gb⟩⟩
  · exact ⟨y₁, Finset.mem_inter.mpr ⟨hy₁_ga, hy₁_h₁⟩⟩
  · exact ⟨y₂, Finset.mem_inter.mpr ⟨hy₂_ga, hy₂_h₂⟩⟩
  · exact ⟨x, Finset.mem_inter.mpr ⟨hx_gb, hx_ga⟩⟩
  · exact False.elim (huv rfl)
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_gb, hz_h₁⟩⟩
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_gb, hz_h₂⟩⟩
  · exact ⟨y₁, Finset.mem_inter.mpr ⟨hy₁_h₁, hy₁_ga⟩⟩
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_h₁, hz_gb⟩⟩
  · exact False.elim (huv rfl)
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_h₁, hz_h₂⟩⟩
  · exact ⟨y₂, Finset.mem_inter.mpr ⟨hy₂_h₂, hy₂_ga⟩⟩
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_h₂, hz_gb⟩⟩
  · exact ⟨z, Finset.mem_inter.mpr ⟨hz_h₂, hz_h₁⟩⟩
  · exact False.elim (huv rfl)

lemma even_card_biUnion {S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hdisj : (S : Set ℕ).PairwiseDisjoint F)
    (heven : ∀ b ∈ S, Even (F b).card) :
    Even (S.biUnion F).card := by
  rw [Finset.card_biUnion hdisj]
  clear hdisj
  induction S using Finset.cons_induction with
  | empty => exact Even.zero
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact (heven a (Finset.mem_cons_self a s)).add
      (ih (fun b hb => heven b (Finset.mem_cons.mpr (Or.inr hb))))

end Jy06Helpers

theorem Conjectures.TriangleLogSaving.Jy06 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let G := Finset.range 35
let I := Finset.range 175
let slots := Finset.range 5
∀ seeds : ℕ → Finset (ℕ × ℕ),
  (∀ i ∈ slots, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ G ∧
    ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ slots) →
  let row := fun r : ℕ => I.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  let line := fun x : ℕ => I.filter fun r => x ∈ row r
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → (line x ∩ line y).card ≤ 2) →
  (¬ ∃ W ∈ G.powersetCard 4, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → (row i ∩ row j).Nonempty) →
  (seeds 0).image Prod.snd = {0,1,2} →
  (∀ i ∈ slots, i ≠ 0 → 0 ∉ (seeds i).image Prod.snd) →
  ∀ D ∈ I.powersetCard 171,
    let H := I.image fun r => row r ∩ D
    test3 D H → full D H →
    ∃ A ∈ (slots.erase 0).powersetCard 2,
      ∀ W ∈ D.powerset, (∀ U ∈ H, Even (U ∩ W).card) → ∀ x ∈ W, x / 35 ∈ A) := by
  open Jy06Helpers in
  intro test3 full G I slots seeds hseeds row line hline2 hnoK4 hseeds0 hno0 D hD H htest3 hfull
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, he₀2, he₁2, he₂2, hall0⟩ :=
    orbit0_seeds_decomp hseeds hseeds0
  have huniq0 : ∀ e ∈ seeds 0, e.2 = 0 → e = e₀ := by
    intro e he he2
    rcases hall0 e he with rfl | rfl | rfl
    · rfl
    · omega
    · omega
  have hmark_in_14 : ∀ i ∈ Finset.Icc 1 4, ∀ e ∈ seeds i, e.2 ∈ Finset.Icc 1 4 := by
    intro i hi e he
    have hi_lt : i < 5 := by have := Finset.mem_Icc.mp hi; omega
    have he2_lt : e.2 < 5 := snd_lt_5 hseeds hi_lt he
    have he2_ne0 : e.2 ≠ 0 := by
      intro h0
      apply hno0 i (Finset.mem_range.mpr hi_lt) (by have := Finset.mem_Icc.mp hi; omega)
      rw [← h0]
      exact Finset.mem_image_of_mem Prod.snd he
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hex_mark1 : ∃ i₁ ∈ Finset.Icc 1 4, ∃ p₁ ∈ seeds i₁, p₁.2 = 1 := by
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    apply not_marks_confined hseeds hno0 he₀ he₀2 huniq0 hD hfull
      (O := Finset.Icc 1 4) (B := ({2, 3, 4} : Finset ℕ))
      Finset.Subset.rfl (by decide)
    · intro i hi e he
      have hm := Finset.mem_Icc.mp (hmark_in_14 i hi e he)
      have hne1 : e.2 ≠ 1 := hnone i hi e he
      have h234 : e.2 = 2 ∨ e.2 = 3 ∨ e.2 = 4 := by omega
      simp [h234]
    · decide
  have hex_mark2 : ∃ i₂ ∈ Finset.Icc 1 4, ∃ p₂ ∈ seeds i₂, p₂.2 = 2 := by
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    apply not_marks_confined hseeds hno0 he₀ he₀2 huniq0 hD hfull
      (O := Finset.Icc 1 4) (B := ({1, 3, 4} : Finset ℕ))
      Finset.Subset.rfl (by decide)
    · intro i hi e he
      have hm := Finset.mem_Icc.mp (hmark_in_14 i hi e he)
      have hne2 : e.2 ≠ 2 := hnone i hi e he
      have h134 : e.2 = 1 ∨ e.2 = 3 ∨ e.2 = 4 := by omega
      simp [h134]
    · decide
  obtain ⟨i₁, hi₁_icc, p₁, hp₁, hp₁2⟩ := hex_mark1
  obtain ⟨i₂, hi₂_icc, p₂, hp₂, hp₂2⟩ := hex_mark2
  have hi₁_bounds := Finset.mem_Icc.mp hi₁_icc
  have hi₂_bounds := Finset.mem_Icc.mp hi₂_icc
  have huniq_m1 : ∀ i ∈ Finset.Icc 1 4, ∀ e ∈ seeds i, e.2 = 1 → (i, e) = (i₁, p₁) := by
    intro i hi e he he2
    exact mark_unique_among_positive_orbits hseeds hline2 hnoK4
      he₀ he₁ he₂ he₀2 hall0 (Or.inl rfl) (Or.inr rfl) (by omega) he₁2 he₂2
      hD htest3 (Finset.mem_Icc.mp hi) hi₁_bounds hi₂_bounds he hp₁ hp₂ he2 hp₁2 hp₂2
  have hall0_swap : ∀ e ∈ seeds 0, e = e₀ ∨ e = e₂ ∨ e = e₁ := by
    intro e he
    rcases hall0 e he with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have huniq_m2 : ∀ i ∈ Finset.Icc 1 4, ∀ e ∈ seeds i, e.2 = 2 → (i, e) = (i₂, p₂) := by
    intro i hi e he he2
    exact mark_unique_among_positive_orbits hseeds hline2 hnoK4
      he₀ he₂ he₁ he₀2 hall0_swap (Or.inr rfl) (Or.inl rfl) (by omega) he₂2 he₁2
      hD htest3 (Finset.mem_Icc.mp hi) hi₂_bounds hi₁_bounds he hp₂ hp₁ he2 hp₂2 hp₁2
  have hi₁_ne_i₂ : i₁ ≠ i₂ := by
    intro heq
    apply not_marks_confined hseeds hno0 he₀ he₀2 huniq0 hD hfull
      (O := (Finset.Icc 1 4).erase i₁) (B := ({3, 4} : Finset ℕ))
      (Finset.erase_subset _ _) (by decide)
    · intro i hi e he
      have hi_icc : i ∈ Finset.Icc 1 4 := Finset.mem_of_mem_erase hi
      have hi_ne1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
      have hm := Finset.mem_Icc.mp (hmark_in_14 i hi_icc e he)
      have hne1 : e.2 ≠ 1 := by
        intro h1
        have hpair := huniq_m1 i hi_icc e he h1
        exact hi_ne1 (congrArg Prod.fst hpair)
      have hne2 : e.2 ≠ 2 := by
        intro h2
        have hpair := huniq_m2 i hi_icc e he h2
        exact hi_ne1 ((congrArg Prod.fst hpair).trans heq.symm)
      have h34 : e.2 = 3 ∨ e.2 = 4 := by omega
      simp [h34]
    · have hcO : ((Finset.Icc 1 4).erase i₁).card = 3 := by
        rw [Finset.card_erase_of_mem hi₁_icc]; decide
      have hcB : ({3, 4} : Finset ℕ).card = 2 := by decide
      rw [hcO, hcB]; decide
  let A := ((slots.erase 0).erase i₁).erase i₂
  have hA_mem : A ∈ (slots.erase 0).powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    have hi₁_s0 : i₁ ∈ slots.erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hi₂_s1 : i₂ ∈ (slots.erase 0).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁_ne_i₂.symm, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
    dsimp [A]
    rw [Finset.card_erase_of_mem hi₂_s1, Finset.card_erase_of_mem hi₁_s0]
    decide
  refine ⟨A, hA_mem, ?_⟩
  intro W hWD hWeven
  have hW_sub_D : W ⊆ D := Finset.mem_powerset.mp hWD
  obtain ⟨hDI, _⟩ := Finset.mem_powersetCard.mp hD
  have hW_sub_I : W ⊆ I := hW_sub_D.trans hDI
  have hrow_even : ∀ r ∈ I, Even (row r ∩ W).card := by
    intro r hrI
    have hU : row r ∩ D ∈ H := Finset.mem_image_of_mem _ hrI
    have hev := hWeven (row r ∩ D) hU
    have heq_inter : (row r ∩ D) ∩ W = row r ∩ W := by
      ext u; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hW_sub_D h2⟩, h2⟩⟩
    rwa [heq_inter] at hev
  have hW_no0 : ∀ u ∈ W, u / 35 ≠ 0 := by
    intro u huW hu0
    have huI : u < 175 := Finset.mem_range.mp (hW_sub_I huW)
    have hult35 : u < 35 := by omega
    have he₀1 : e₀.1 < 35 := fst_lt_35 hseeds (by omega) he₀
    let g := (e₀.1 + u) % 35
    have hg : g < 35 := Nat.mod_lt _ (by omega)
    have hx₀_eq : shift35 e₀.1 g = u :=
      ((mod35_eq_iff_shift35 he₀1 hult35 hg).mp rfl).symm
    obtain ⟨hpart, hx₀not⟩ := row0_partition hseeds hno0 he₀ he₀2 huniq0 hg
    rw [hx₀_eq] at hpart hx₀not
    let U_bi := (Finset.Icc 1 4).biUnion fun b => row (35 * b + g)
    have hpart' : row g = insert u U_bi := hpart
    have hx₀not' : u ∉ U_bi := hx₀not
    have hinter_eq : row g ∩ W = insert u (U_bi ∩ W) := by
      rw [hpart']
      ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hvW⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hv, hvW⟩
      · rintro (rfl | ⟨hv, hvW⟩)
        · exact ⟨Or.inl rfl, huW⟩
        · exact ⟨Or.inr hv, hvW⟩
    have hunot_inter : u ∉ U_bi ∩ W := fun h => hx₀not' (Finset.mem_inter.mp h).1
    have hbi_inter : U_bi ∩ W = (Finset.Icc 1 4).biUnion (fun b => row (35 * b + g) ∩ W) := by
      ext v; simp only [U_bi, Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨a, ha, hv⟩, hvW⟩ => ⟨a, ha, hv, hvW⟩,
             fun ⟨a, ha, hv, hvW⟩ => ⟨⟨a, ha, hv⟩, hvW⟩⟩
    have hev_bi : Even (U_bi ∩ W).card := by
      rw [hbi_inter]
      apply even_card_biUnion
      · intro b₁ hb₁ b₂ hb₂ hne
        rw [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
        exact (row_block_disjoint hseeds hg hb₁ hb₂ hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact hrow_even (35 * b + g) (Finset.mem_range.mpr (by omega))
    have hev_g : Even (row g ∩ W).card :=
      hrow_even g (Finset.mem_range.mpr (by omega))
    rw [hinter_eq, Finset.card_insert_of_notMem hunot_inter] at hev_g
    rcases hev_bi with ⟨k₁, hk₁⟩
    rcases hev_g with ⟨k₂, hk₂⟩
    omega
  have hW_no_single : ∀ (b ib : ℕ) (pb : ℕ × ℕ),
      (b = 1 ∨ b = 2) → (1 ≤ ib ∧ ib ≤ 4) → pb ∈ seeds ib → pb.2 = b →
      (∀ i ∈ Finset.Icc 1 4, ∀ e ∈ seeds i, e.2 = b → (i, e) = (ib, pb)) →
      ∀ u ∈ W, u / 35 ≠ ib := by
    intro b ib pb hb hib hpb hpb2 huniq u huW huib
    have huI : u < 175 := Finset.mem_range.mp (hW_sub_I huW)
    have hpb1 : pb.1 < 35 := fst_lt_35 hseeds (by omega) hpb
    let g := (pb.1 + u % 35) % 35
    have hg : g < 35 := Nat.mod_lt _ (by omega)
    have hb_bounds : 1 ≤ b ∧ b ≤ 2 := by rcases hb with rfl | rfl <;> omega
    have hr_I : 35 * b + g ∈ I := Finset.mem_range.mpr (by omega)
    have hsingle : row (35 * b + g) ∩ W = {u} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro ⟨hvr, hvW⟩
        have hv0 : v / 35 ≠ 0 := hW_no0 v hvW
        rw [row_def_iff] at hvr
        obtain ⟨hvlt, e, he, hm, hor⟩ := hvr
        have hrdiv : (35 * b + g) / 35 = b := by omega
        have hrmod : (35 * b + g) % 35 = g := by omega
        rw [hrdiv] at hor
        rw [hrmod] at hm
        have heb : e.2 = b := hor.resolve_left (by omega)
        have hv_icc : v / 35 ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpair := huniq (v / 35) hv_icc e he heb
        have hv_div_eq : v / 35 = ib := congrArg Prod.fst hpair
        have he_eq : e = pb := congrArg Prod.snd hpair
        rw [he_eq] at hm
        have hv_mod_lt : v % 35 < 35 := Nat.mod_lt _ (by omega)
        have hu_mod_lt : u % 35 < 35 := Nat.mod_lt _ (by omega)
        have hv_mod_eq : v % 35 = u % 35 := by
          dsimp [g] at hm; omega
        omega
      · rintro rfl
        refine ⟨?_, huW⟩
        rw [row_def_iff]
        refine ⟨huI, pb, by rwa [huib], ?_, ?_⟩
        · dsimp [g]; omega
        · right; rw [hpb2]; omega
    have hev := hrow_even (35 * b + g) hr_I
    rw [hsingle, Finset.card_singleton] at hev
    rcases hev with ⟨k, hk⟩
    omega
  intro x hxW
  have hxI : x < 175 := Finset.mem_range.mp (hW_sub_I hxW)
  have hx_ne0 : x / 35 ≠ 0 := hW_no0 x hxW
  have hx_ne1 : x / 35 ≠ i₁ :=
    hW_no_single 1 i₁ p₁ (Or.inl rfl) hi₁_bounds hp₁ hp₁2 huniq_m1 x hxW
  have hx_ne2 : x / 35 ≠ i₂ :=
    hW_no_single 2 i₂ p₂ (Or.inr rfl) hi₂_bounds hp₂ hp₂2 huniq_m2 x hxW
  dsimp [A, slots]
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
  exact ⟨hx_ne2, hx_ne1, hx_ne0, by omega⟩
