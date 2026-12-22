import Mathlib

open Filter Set
open scoped Topology

namespace CommonEigen

structure Cone (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nn : ∀ {p}, ok p → ∀ y, 0 ≤ p y
  sc : ∀ {p}, ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add : ∀ {p q}, ok p → ok q → ok (p + q)
  shift : ∀ {p}, ok p → ∀ x, ok (p ∘ act x)
  unit : ∀ {p}, ok p → ∀ x, p (act x e) = p x
  comm : ∀ {p}, ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bd : ∀ x, ∃ C : ℝ, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Cone

variable {X : Type*} (D : Cone X)

def slice := {p | D.ok p ∧ p D.e = 1}

theorem compact : IsCompact D.slice := by
  choose C hC using D.bd
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := C x))).of_isClosed_subset
  · exact D.closed.inter (isClosed_eq (continuous_apply D.e) continuous_const)
  · intro p hp x _
    exact ⟨D.nn hp.1 x, by simpa [hp.2] using hC x p hp.1⟩

def half (x : X) (a b : ℝ) := {p : X → ℝ | ∀ y, a * p y ≤ b * p (D.act x y)}

theorem closedHalf (x : X) (a b : ℝ) : IsClosed (D.half x a b) := by
  unfold half
  rw [ofPred_forall]
  exact isClosed_iInter (fun y => isClosed_le (by fun_prop) (by fun_prop))

def keeps (p q : X → ℝ) := ∀ x a b, p ∈ D.half x a b → q ∈ D.half x a b

def test (x : X) (b : ℝ) := D.half x b 1 ∪ D.half x (-b) (-1)

def fast (p : X → ℝ) (x : X) (b : ℝ) :=
  ¬ ∀ᶠ n : ℕ in atTop, p ((D.act x)^[n] D.e) < b^n

variable {D} {p q r : X → ℝ}

lemma scaleOK (hq : D.ok q ∧ D.keeps p q) {c : ℝ} (hc : 0 ≤ c) :
    D.ok (c • q) ∧ D.keeps p (c • q) := by
  refine ⟨D.sc hq.1 c hc, ?_⟩
  intro x a b h y
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hq.2 x a b h y) hc]

lemma addOK (hq : D.ok q ∧ D.keeps p q) (hr : D.ok r ∧ D.keeps p r) :
    D.ok (q + r) ∧ D.keeps p (q + r) := by
  refine ⟨D.add hq.1 hr.1, ?_⟩
  intro x a b h y
  simp only [Pi.add_apply]
  linarith only [hq.2 x a b h y, hr.2 x a b h y]

lemma shiftOK (hq : D.ok q ∧ D.keeps p q) (u : X) :
    D.ok (q ∘ D.act u) ∧ D.keeps p (q ∘ D.act u) := by
  refine ⟨D.shift hq.1 u, ?_⟩
  intro x a b h y
  simp only [Function.comp_apply, D.comm hq.1 u x]
  exact hq.2 x a b h (D.act u y)

lemma step (hp : p ∈ D.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ D.slice, D.keeps p q ∧ q ∈ D.test x b ∧ (D.fast p x b → q ∈ D.half x b 1) := by
  classical
  let f := fun (n : ℕ) (y : X) => p ((D.act x)^[n] y) / b^n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n : ℕ) : f (n+1) = b⁻¹ • (f n ∘ D.act x) := by
    ext y
    simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    field_simp
  have hf (n : ℕ) : D.ok (f n) ∧ D.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ h => h⟩
    | succ n ih => rw [fs]; exact scaleOK (shiftOK ih x) (by positivity)
  have hfn (n : ℕ) (y : X) := D.nn (hf n).1 y
  let t := fun n => ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n : ℕ) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ f _
  have ht (n : ℕ) : D.ok (t n) ∧ D.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ h => h⟩
    | succ n ih => rw [ts]; exact addOK ih (hf _)
  have hte (n : ℕ) : 1 ≤ t n D.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (hfn _ _))
  have hpos (n : ℕ) : 0 < t n D.e := lt_of_lt_of_le one_pos (hte n)
  have tel (n : ℕ) (y : X) : t n (D.act x y) = b * (t n y + f (n+1) y - p y) := by
    have hs (i : ℕ) : f i (D.act x y) = b * f (i+1) y := by
      rw [fs, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hb.ne']
      rfl
    induction n with
    | zero =>
      change t 0 (D.act x y) = b * (t 0 y + f (0+1) y - p y)
      rw [t0]
      simpa [f0] using hs 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, hs]
      ring
  let g := fun n => (t n D.e)⁻¹ • t n
  have hg (n : ℕ) : g n ∈ D.slice ∧ D.keeps p (g n) := by
    have h := scaleOK (ht n) (inv_pos.mpr (hpos n)).le
    exact ⟨⟨h.1, inv_mul_cancel₀ (hpos n).ne'⟩, h.2⟩
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q, hq, hlim⟩ := D.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n in (u : Filter ℕ), g n ∈ D.slice from
      Eventually.of_forall fun n => (hg n).1))
  have hqg : Tendsto g (u : Filter ℕ) (𝓝 q) := hlim
  have lim := tendsto_pi_nhds.mp hqg
  refine ⟨q, hq, ?_, ?_⟩
  · intro y a c h
    exact (D.closedHalf y a c).mem_of_tendsto hqg (Eventually.of_forall fun n => (hg n).2 y a c h)
  by_cases hsum : Summable (fun n => f n D.e)
  · have he := hsum.tendsto_atTop_zero
    refine ⟨Or.inr ?_, fun h => (h ?_).elim⟩
    · intro y
      obtain ⟨C, hC⟩ := D.bd y
      have hf0 : Tendsto (fun n => f n y) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun n => C * f n D.e) atTop (𝓝 0) by simpa using he.const_mul C)
        · exact fun n => hfn n y
        · exact fun n => hC _ (hf n).1
      have hl := (hf0.comp (tendsto_add_atTop_nat 1)).mono_left hu
      have hle : q (D.act x y) ≤ b * (q y + 0) := by
        apply le_of_tendsto_of_tendsto' (lim _) (((lim y).add hl).const_mul b)
        intro n
        change (t n D.e)⁻¹ * t n (D.act x y) ≤ b * ((t n D.e)⁻¹ * t n y + f (n+1) y)
        rw [tel]
        field_simp [hpos n]
        rw [mul_add, mul_div_cancel₀ _ (hpos n).ne']
        linarith [mul_le_mul_of_nonneg_right (hte n) (hfn (n+1) y), D.nn hp.1 y]
      linarith
    · filter_upwards [he.eventually (gt_mem_nhds one_pos)] with n hn
      change p ((D.act x)^[n] D.e) / b^n < 1 at hn
      exact (div_lt_one (pow_pos hb n)).mp hn
  · have htend : Tendsto (fun n => t n D.e) (u : Filter ℕ) atTop := by
      have hz := (not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => hfn n D.e)).mp hsum
      simpa only [t, Finset.sum_apply, Function.comp_def] using
        (hz.comp (tendsto_add_atTop_nat 1)).mono_left hu
    have hhalf : q ∈ D.half x b 1 := by
      intro y
      have hl := (tendsto_const_nhds (x := p y)).div_atTop htend
      have hle : b * (q y - 0) ≤ q (D.act x y) := by
        apply le_of_tendsto_of_tendsto' (((lim y).sub hl).const_mul b) (lim _)
        intro n
        change b * ((t n D.e)⁻¹ * t n y - p y / t n D.e) ≤ (t n D.e)⁻¹ * t n (D.act x y)
        rw [tel]
        field_simp [hpos n]
        linarith [hfn (n+1) y]
      linarith
    exact ⟨Or.inl hhalf, fun _ => hhalf⟩

lemma mult (hq : q ∈ D.slice) (ht : ∀ y : X, ∀ b : ℝ, 0 < b → q ∈ D.test y b)
    (y z : X) : q (D.act y z) = q y * q z := by
  have hq0 := D.nn hq.1 y
  have hi := D.unit hq.1 y
  have he := hq.2
  apply le_antisymm
  · have hl : Tendsto (fun b : ℝ => b * q z) (𝓝[>] (q y)) (𝓝 (q y * q z)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with b hb
    change q y < b at hb
    rcases ht y b (hq0.trans_lt hb) with ht' | ht'
    · have := ht' D.e
      rw [hi, he] at this
      linarith
    · linarith [ht' z]
  · rcases hq0.eq_or_lt with h0|h0
    · rw [← h0, zero_mul]
      exact D.nn hq.1 _
    have hl : Tendsto (fun b : ℝ => b * q z) (𝓝[<] (q y)) (𝓝 (q y * q z)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with b hb hb0
    change b < q y at hb
    rcases ht y b hb0 with ht' | ht'
    · linarith [ht' z]
    · have := ht' D.e
      rw [hi, he] at this
      linarith

lemma find (hp : p ∈ D.slice) (x : X) :
    ∃ q ∈ D.slice, (∀ y z : X, q (D.act y z) = q y * q z) ∧
      ∀ b : ℝ, q x < b → ∀ᶠ n : ℕ in atTop, p ((D.act x)^[n] D.e) < b^n := by
  classical
  let B := {b : ℝ // 0 < b ∧ D.fast p x b}
  let H (b : B) := D.half x b.val 1
  let K := D.slice ∩ ⋂ b : B, H b
  have hk : K.Nonempty := by
    apply D.compact.inter_iInter_nonempty H (fun b => D.closedHalf _ _ _)
    intro s
    rcases s.eq_empty_or_nonempty with hs|hs
    · exact ⟨p, hp, by simp [hs]⟩
    obtain ⟨c, hc, hmax⟩ := s.exists_max_image (fun b => b.val) hs
    obtain ⟨q, hq, _, _, hhigh⟩ := step hp x c.property.1
    refine ⟨q, hq, mem_iInter₂.mpr ?_⟩
    intro b hb y
    exact (mul_le_mul_of_nonneg_right (hmax b hb) (D.nn hq.1 y)).trans (hhigh c.property.2 y)
  have hK : IsCompact K := D.compact.inter_right
    (isClosed_iInter (fun b : B => D.closedHalf x b.val 1))
  let T := X × {b : ℝ // 0 < b}
  let A (t : T) := D.test t.1 t.2.val
  have had : ∀ s : Finset T, (K ∩ ⋂ t ∈ s, A t).Nonempty := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hk
    | @insert t s _ ih =>
      obtain ⟨q, hq, hqs⟩ := ih
      obtain ⟨r, hr, hkq, hrt, _⟩ := step hq.1 t.1 t.2.property
      refine ⟨r, ⟨hr, mem_iInter.mpr (fun b => hkq _ _ _ (mem_iInter.mp hq.2 b))⟩,
        mem_iInter₂.mpr ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hrt
      · rcases mem_iInter₂.mp hqs i hi with h1 | h2
        · exact Or.inl (hkq _ _ _ h1)
        · exact Or.inr (hkq _ _ _ h2)
  obtain ⟨q, hq, hA⟩ := hK.inter_iInter_nonempty A (fun t =>
    (D.closedHalf _ _ _).union (D.closedHalf _ _ _)) had
  refine ⟨q, hq.1, mult hq.1 (fun y b hb => mem_iInter.mp hA (y, ⟨b, hb⟩)), ?_⟩
  intro b hb
  by_contra hn
  have hu := mem_iInter.mp hq.2 ⟨b, (D.nn hq.1.1 x).trans_lt hb, hn⟩ D.e
  change b * q D.e ≤ 1 * q (D.act x D.e) at hu
  rw [hq.1.2, D.unit hq.1.1] at hu
  linarith

end Cone
end CommonEigen


theorem Conjectures.Bsd.ClosureEigenvectorFind : (by classical exact ∀ {X : Type*} (ok : (X → ℝ) → Prop) (e : X) (act : X → X → X), (∀ {p : X → ℝ}, ok p → ∀ y : X, 0 ≤ p y) → (∀ {p : X → ℝ}, ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)) → (∀ {p q : X → ℝ}, ok p → ok q → ok (p + q)) → (∀ {p : X → ℝ}, ok p → ∀ x : X, ok (Function.comp p (act x))) → (∀ {p : X → ℝ}, ok p → ∀ x : X, p (act x e) = p x) → (∀ {p : X → ℝ}, ok p → ∀ x y z : X, p (act x (act y z)) = p (act y (act x z))) → (∀ x : X, ∃ C : ℝ, ∀ (p : X → ℝ), ok p → p x ≤ C * p e) → IsClosed {p : X → ℝ | ok p} → ∀ (p : X → ℝ), ok p ∧ p e = 1 → ∀ x : X, ∃ q : X → ℝ, ok q ∧ q e = 1 ∧ (∀ y z : X, q (act y z) = q y * q z) ∧ (∀ b : ℝ, q x < b → Filter.Eventually (fun n : ℕ => p ((act x)^[n] e) < b ^ n) Filter.atTop)) := by
  intro X ok e act hn hs ha ht hu hc hb hcl p hp x
  let D : CommonEigen.Cone X := ⟨ok, e, act, hn, hs, ha, ht, hu, hc, hb, hcl⟩
  obtain ⟨q, hq, hm, hq'⟩ := CommonEigen.Cone.find (D := D) (p := p) hp x
  exact ⟨q, hq.1, hq.2, hm, hq'⟩
