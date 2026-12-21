import Conjectures.Erdos.Oai14OrderTriple.Periods

/-
SPDX-License-Identifier: Apache-2.0
A prescribed number of simultaneous phases, with a lower floor on the translation.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
structure PairwiseMod (m : ι → ℕ) : Prop where
  pos (i : ι) : 0 < m i
  pair {i j : ι} : i ≠ j → (m i).Coprime (m j)

lemma PairwiseMod.place (h : PairwiseMod m) (ht : 0 < τ) (hu : 0 ≤ u) (p : ι → ℕ)
    (hp : ∀ i, τ*(p i:ℝ) ≤ u) :
    ∃ N : ℕ, u ≤ τ*N ∧ τ*N ≤ u+2*τ*(∏ i, (m i:ℝ)) ∧
       ∀ i, ∃ k : ℕ, N = p i + m i*k ∧ k ≤ N := by
  have he : ∀ i ∈ (univ : Finset ι), m i ≠ 0 := fun i _ => (h.pos i).ne'
  have hp' : (↑(univ : Finset ι) : Set ι).Pairwise (Function.onFun Nat.Coprime m) :=
    fun _ _ _ _ hne => h.pair hne
  let P := ∏ i, m i
  let c := Nat.chineseRemainderOfFinset p m univ he hp'
  let l := ⌈u/(τ*P)⌉₊
  have hP : 0 < P := prod_pos (fun i _ => h.pos i)
  have hP' : 0 < τ*P := by positivity
  have hm : u ≤ τ*↑(c.val + P*l) := by
    push_cast
    rw [mul_add,← mul_assoc]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (div_le_iff₀' hP').mp (Nat.le_ceil _)
  refine ⟨c.val+P*l,hm,?_,fun i => ?_⟩
  · have hc : (c.val:ℝ) < P := by exact_mod_cast Nat.chineseRemainderOfFinset_lt_prod p m he hp'
    have hl : (l:ℝ) < u/(τ*P)+1 := Nat.ceil_lt_add_one (div_nonneg hu hP'.le)
    have hn := mul_lt_mul_of_pos_left hl hP'
    rw [mul_add,mul_div_cancel₀ _ hP'.ne',mul_one] at hn
    rw [← Nat.cast_prod]
    change τ * _ ≤ u + 2*τ*P
    push_cast
    nlinarith only [hn,mul_lt_mul_of_pos_left hc ht]
  · have h₁ : p i ≤ c.val+P*l := by exact_mod_cast le_of_mul_le_mul_left ((hp i).trans hm) ht
    have h₂ : c.val+P*l ≡ p i [MOD m i] := by
      have hd : m i ∣ P := dvd_prod_of_mem _ (mem_univ i)
      simpa using (c.property i (mem_univ _)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd l))
    obtain ⟨k,hk⟩ := h₂.symm.dvd'
    have heq : c.val+P*l = p i + m i*k := by omega
    exact ⟨k,heq,(Nat.le_mul_of_pos_left k (h.pos i)).trans (by omega)⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous approximation by a nonnegative multiple of each period with a uniform error.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
def Hits (τ R x z : ℝ) := ∃ k : ℕ, |x - (z + k*R)| ≤ τ

structure Clock (R : ι → ℝ) (τ B : ℝ) (n : ℕ) where
  m : ι → ℕ
  coprime : PairwiseMod m
  pos : 0 < τ
  width : 2*τ*(∏ i, (m i:ℝ)) ≤ B
  height : 0 < B
  close (i : ι) : (n+2:ℝ)*B*|τ*m i-R i| ≤ τ^2

variable {R : ι → ℝ} {B : ℝ}

lemma Clock.read (h : Clock R τ B n) (hu : 0 ≤ u) (hv : u ≤ (n+1:ℝ)*B) (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ u) :
    ∃ x, u ≤ x ∧ x ≤ u+B ∧ ∀ i, Hits (2*τ) (R i) x (z i) := by
  let p (i : ι) := ⌊z i/τ⌋₊
  have hp (i) : τ*p i ≤ z i :=
    (le_div_iff₀' h.pos).mp (Nat.floor_le (div_nonneg (hz i).1 h.pos.le))
  obtain ⟨N,hN,hN',hn⟩ := h.coprime.place h.pos hu p (fun i => (hp i).trans (hz i).2)
  have hx := hN'.trans (add_le_add le_rfl h.width)
  refine ⟨τ*N,hN,hx,fun i => ?_⟩
  obtain ⟨k,hk,hk'⟩ := hn i
  refine ⟨k,?_⟩
  have h₁ : |τ*p i-z i| ≤ τ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hp _))]
    have hl : z i/τ < p i+1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀' h.pos).mp hl]
  have h₂ : (k:ℝ)*|τ*h.m i - R i| ≤ τ := by
    have hh : τ*k ≤ (n+2:ℝ)*B := by
      have hh := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ N by exact_mod_cast hk') h.pos.le
      linarith
    apply le_of_mul_le_mul_left _ h.pos
    rw [← mul_assoc,← pow_two]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (h.close i)
  rw [hk,Nat.cast_add,Nat.cast_mul,show τ*((p i:ℝ)+h.m i*k) - (z i+k*R i) =
    τ*p i-z i + k*(τ*h.m i-R i) by ring,two_mul]
  exact (abs_add_le ..).trans (add_le_add h₁ (by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact h₂))

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Separated phase slots indexed by rank. The same rank can be queried on any prescribed set of phases.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
variable {R : ι → ℝ} {B : ℝ}

def start (B : ℝ) (a : ℕ) := (2*a+1:ℝ)*B

lemma start_ge (hB : 0 < B) (a : ℕ) : B ≤ start B a :=
  le_mul_of_one_le_left hB.le (le_add_of_nonneg_left (by positivity))

lemma start_gap (hB : 0 < B) (h : a < b) : start B a + 2*B ≤ start B b := by
  rw [start,start,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hB.le
  have ht : (a:ℝ)+1 ≤ b := by exact_mod_cast h
  linarith

structure Stamp (R : ι → ℝ) (τ B : ℝ) (n : ℕ) where
  atRank : ℕ → (ι → ℝ) → ℝ
  pos : 0 < B
  bound (j : ℕ) (z : ι → ℝ) :
    start B j ≤ atRank j z ∧ atRank j z ≤ start B j+B
  phase (j : ℕ) (z : ι → ℝ) (hj : 2*j ≤ n) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ B) (i : ι) :
    Hits (2*τ) (R i) (atRank j z) (z i)

def Clock.stamp (h : Clock R τ B n) : Stamp R τ B n := by
  have good (j : ℕ) (z : ι → ℝ) : ∃ x, (start B j ≤ x ∧ x ≤ start B j+B) ∧
      (2*j ≤ n → (∀ i, 0 ≤ z i ∧ z i ≤ B) → ∀ i, Hits (2*τ) (R i) x (z i)) := by
    by_cases hg : 2*j ≤ n ∧ ∀ i, 0 ≤ z i ∧ z i ≤ B
    · have hb := start_ge h.height j
      have hu : start B j ≤ (n+1:ℝ)*B := mul_le_mul_of_nonneg_right
        (add_le_add (by exact_mod_cast hg.1 : (2:ℝ)*j ≤ n) le_rfl) h.height.le
      obtain ⟨x,hx,hx',hy⟩ := h.read (h.height.le.trans hb) hu z fun i =>
        ⟨(hg.2 i).1,(hg.2 i).2.trans hb⟩
      exact ⟨x,⟨hx,hx'⟩,fun _ _ => hy⟩
    exact ⟨_,⟨le_rfl,le_add_of_nonneg_right h.height.le⟩,fun e f => False.elim (hg ⟨e,f⟩)⟩
  exact ⟨fun j z => (good j z).choose,h.height,fun j z => (good j z).choose_spec.1,
    fun j z => (good j z).choose_spec.2⟩

omit [Fintype ι] in
lemma Stamp.gap (h : Stamp R τ B n) {z z' : ι → ℝ} (he : a < b) :
    h.atRank a z + B ≤ h.atRank b z' := by
  linarith only [(h.bound a z).2,(h.bound b z').1,start_gap h.pos he]

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform supply of unramified primes in short logarithmic intervals, avoiding a fixed modulus.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}

def Free (K : Type) [Field K] [NumberField K] (D : ℕ) (p : Nat.Primes) :=
  ¬p.val ∣ D ∧ ¬(p.val:ℤ) ∣ discr K

def Supply (K : Type) [Field K] [NumberField K] (D : ℕ) (L ξ : ℝ) :=
  ∀ x, L ≤ x → ∃ p : Nat.Primes, Free K D p ∧ x < log p.val ∧ log p.val ≤ x+ξ

lemma prime_supply (K : Type) [Field K] [NumberField K] {D : ℕ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in atTop, Supply K D (u^2) (exp (-c*u)) := by
  obtain ⟨c,hc,hh⟩ := PrimeEstimate.result.exists_prime
  refine ⟨c,hc,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hh
  have ht : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (eventually_ge_atTop M),
    ht.eventually (eventually_ge_atTop (log D)),
    ht.eventually (eventually_ge_atTop (log (discr K).natAbs))] with u hu hd hk
  intro x hx
  obtain ⟨p,hp,hp'⟩ := hM x (le_trans hu hx)
  have hv : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have h₁ : (D:ℝ) < p.val := (log_lt_log_iff (by positivity) hv).mp (lt_of_le_of_lt (hd.trans hx) hp)
  have hn := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have h₂ : ((discr K).natAbs:ℝ) < p.val :=
    (log_lt_log_iff (by positivity) hv).mp (lt_of_le_of_lt (hk.trans hx) hp)
  refine ⟨p,⟨fun h => h₁.not_ge (by exact_mod_cast Nat.le_of_dvd hD h),
    fun h => h₂.not_ge (by exact_mod_cast Nat.le_of_dvd hn (Int.natCast_dvd.mp h))⟩,hp,?_⟩
  exact hp'.le.trans (add_le_add le_rfl (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_sqrt_of_sq_le hx) (by linarith))))

lemma bertrand (hx : 1 ≤ x) : ∃ p : Nat.Primes, x < p.val ∧ (p.val:ℝ) ≤ 2*x := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (Nat.floor_pos.mpr hx).ne'
  refine ⟨⟨p,hp⟩,(Nat.lt_floor_add_one x).trans_le ?_,?_⟩
  · exact_mod_cast hl
  exact (show (p:ℝ) ≤ 2*⌊x⌋₊ by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Nominal logarithmic intervals and their enlarged physical bands.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice

variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}


structure Arc where
  x : ℝ
  w : ℝ
  pos : 0 < w

namespace Arc
variable (E : Arc)
def endPt := E.x + E.w
def shift (t : ℝ) : Arc := ⟨t+E.x,E.w,E.pos⟩
def band : Band := ⟨exp E.x,exp E.endPt,exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ E.pos)⟩

lemma band_len : E.band.len = E.w := by
  rw [Band.len,band,← exp_sub,log_exp,endPt]
  ring

lemma band_log {r : ℝ} (hr : 0 < r) : r ∈ E.band ↔ E.x ≤ log r ∧ log r < E.endPt := by
  rw [Band.mem_iff,band,le_log_iff_exp_le hr,log_lt_iff_lt_exp hr]

lemma shift_scale (t : ℝ) : (E.shift t).band = E.band.scale (exp t) (exp_pos t) := by
  apply Band.ext <;> simp [band,shift,endPt,add_assoc,exp_add]

def pad (t δ : ℝ) : Band where
  lo := exp (t+E.x-|δ|)
  hi := exp (t+E.endPt+|δ|)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (by unfold endPt; linarith [E.pos,abs_nonneg δ])

lemma pad_len (t : ℝ) (hd : 0 ≤ d) : (E.pad t d).len = E.w+2*d := by
  rw [Band.len,pad,← exp_sub,log_exp,endPt,abs_of_nonneg hd]
  ring

lemma pad_mem (hr : 0 < r) :
    r ∈ E.pad t d ↔ t+E.x-|d| ≤ log r ∧ log r < t+E.endPt+|d| := by
  rw [Band.mem_iff,pad,le_log_iff_exp_le hr,log_lt_iff_lt_exp hr]

lemma shift_pad (u t : ℝ) :
    (E.shift u).pad t d = (E.pad t d).scale (exp u) (exp_pos u) := by
  apply Band.ext <;> simp only [pad,shift,endPt,Band.lo_scale,Band.hi_scale,← exp_add]
  · congr 1; ring
  · congr 1; ring

end Arc

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Exact logarithmic control of the required leaf band, uniform over the tree.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice

variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}


def shade (T : Layout) (i : T.Loc) := (T.depth i:ℝ)*log (1/2)

lemma exp_shade (i : T.Loc) : exp (shade T i) = T.share i := by
  rw [shade,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<1/2)]
  rfl

lemma leaf_loss (g : OAI.NumberTheory.Beal.Angle) (E : Band) :
    log (1/2)+log E.lo - 3*g.η ≤ log (g.leaf E).lo ∧
    log (g.leaf E).hi ≤ log (1/2)+log E.hi + 3*g.η := by
  have hl := log_le_log (g.leaf E).pos (show (g.leaf E).lo ≤ 1/2*E.lo by
    rw [OAI.NumberTheory.Beal.Angle.leaf_lo]
    exact mul_le_mul_of_nonneg_right (by linarith [g.pos]) E.pos.le)
  have hu := log_le_log (mul_pos (by norm_num : (0:ℝ)<1/2) E.hi_pos)
    (show 1/2*E.hi ≤ (g.leaf E).hi by
      rw [OAI.NumberTheory.Beal.Angle.leaf_hi]
      exact mul_le_mul_of_nonneg_right (by linarith [g.pos]) E.hi_pos.le)
  rw [log_mul (by norm_num) E.pos.ne'] at hl
  rw [log_mul (by norm_num) E.hi_pos.ne'] at hu
  have he := g.leaf_len_le E
  rw [Band.len,Band.len,log_div (g.leaf E).hi_pos.ne' (g.leaf E).pos.ne',
    log_div E.hi_pos.ne' E.pos.ne'] at he
  constructor <;> linarith

lemma needed (U : Fan η T I) (E : Band) (i : T.Loc) :
    shade T i + log E.lo - 3*(T.depth i:ℝ)*η ≤ log (U.needs E i).lo ∧
      log (U.needs E i).hi ≤ shade T i + log E.hi + 3*(T.depth i:ℝ)*η := by
  induction U generalizing E with
  | tip => simp [Fan.needs,shade,Layout.depth]
  | @join l r g he U V hl hr =>
    obtain ⟨hu,hv⟩ := leaf_loss g E
    rw [he] at hu hv
    change l.Loc ⊕ r.Loc at i
    cases i with
    | inl i =>
      obtain ⟨hx,hy⟩ := hl (g.leaf E) i
      rw [show (Fan.join g he U V).needs E (Sum.inl i) = U.needs (g.leaf E) i from rfl]
      simp only [Layout.depth,shade,Sum.elim_inl,Nat.cast_add,Nat.cast_one] at hx hy ⊢
      constructor <;> linarith
    | inr i =>
      obtain ⟨hx,hy⟩ := hr (g.leaf E) i
      rw [show (Fan.join g he U V).needs E (Sum.inr i) = V.needs (g.leaf E) i from rfl]
      simp only [Layout.depth,shade,Sum.elim_inr,Nat.cast_add,Nat.cast_one] at hx hy ⊢
      constructor <;> linarith

lemma needed_pad (U : Fan η T I) (E : Arc) (i : T.Loc) (hη : 0 ≤ η)
    (hd : 3*T.height*η ≤ d) : U.needs E.band i ≤ E.pad (shade T i) d := by
  have he : 3*(T.depth i:ℝ)*η ≤ |d| :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (T.depth_le i)) (by norm_num)) hη).trans (hd.trans (le_abs_self _))
  obtain ⟨h₁,h₂⟩ := needed U E.band i
  rw [Band.le_iff,← log_le_log_iff (E.pad _ d).pos (U.needs _ i).pos,
    ← log_le_log_iff (U.needs _ i).hi_pos (E.pad _ d).hi_pos]
  simp only [Arc.band,Arc.pad,log_exp] at h₁ h₂ ⊢
  constructor <;> linarith

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Coverage on the logarithmic line, with translations by a multiple of the field degree.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice

variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}


variable {σ : Gal(K/ℚ)} {M N : Multiset (Slot K)}

def Roof (p : Nat.Primes) (σ : Gal(K/ℚ)) (d : ℝ) (M : Multiset (Slot K)) (z w : ℝ) :=
  ∀ y, z ≤ y → y < z+w →
    ∃ s ∈ M, s.σ = σ ∧ ∃ k : ℕ, finrank ℚ K ∣ k ∧
      exp (d+y+k*log p.val) ∈ s.band

lemma empty_roof : Roof p σ d M z 0 := by
  intro y h h'
  linarith

lemma Roof.more (h : Roof p σ d M z w) (he : M ≤ N) : Roof p σ d N z w := by
  intro y hy hy'
  obtain ⟨s,hs,hr⟩ := h y hy hy'
  exact ⟨s,Multiset.mem_of_le he hs,hr⟩

lemma Roof.next (h : Roof p σ d M z w) (h' : Roof p σ d M (z+w) u) :
    Roof p σ d M z (w+u) := by
  intro y hy hy'
  rcases lt_or_ge y (z+w) with hh|hh
  · exact h y hy hh
  exact h' y hh (by linarith)

lemma Roof.shorter (h : Roof p σ d M z w) (he : u ≤ w) : Roof p σ d M z u :=
  fun y hy h' => h y hy (lt_of_lt_of_le h' (add_le_add le_rfl he))

def ePeriod (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  finrank ℚ K*log p.val

lemma fill (E : Arc) (he : Hits τ (ePeriod K p) E.x z)
    (hm : (⟨σ,E.pad d τ⟩ : Slot K) ∈ M) : Roof p σ d M z E.w := by
  intro y hy hy'
  obtain ⟨k,hk⟩ := he
  unfold ePeriod at hk
  obtain ⟨hw,hv⟩ := abs_le.mp hk
  refine ⟨_,hm,rfl,finrank ℚ K*k,dvd_mul_right _ _,?_⟩
  rw [E.pad_mem (exp_pos _),log_exp,Nat.cast_mul,Arc.endPt]
  constructor <;> linarith only [hy,hy',hw,hv,le_abs_self τ]

lemma Hits.shift {z x y : ℝ} (h : Hits τ r x z) :
    Hits τ r (x+y) (z+y) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rwa [show x+y-(z+y+k*r) = x-(z+k*r) by ring]⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Index the nominal bands by leaf and automorphism, before enlargement to physical marker lists.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice

variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}


abbrev Key (T : Layout) (K : Type) [Field K] [NumberField K] := T.Loc × Gal(K/ℚ)
abbrev Book (T : Layout) (K : Type) [Field K] [NumberField K] :=
  Key T K → Multiset Arc

def stamp (i : T.Loc) (σ : Gal(K/ℚ)) (d : ℝ) (E : Arc) : Slot K :=
  ⟨σ,E.pad (shade T i) d⟩

def printAt (d : ℝ) : Book T K →+ (T.Loc → Multiset (Slot K)) where
  toFun M i := ∑ σ, (M (i,σ)).map (stamp i σ d)
  map_zero' := by ext; simp
  map_add' := by intros; funext; simp [sum_add_distrib]

def spanOf : Multiset Arc →+ ℝ where
  toFun m := (m.map Arc.w).sum
  map_zero' := by simp
  map_add' := by intros; simp

def amount (M : Book T K) (i : T.Loc) := ∑ σ, spanOf (M (i,σ))
def pieces (M : Book T K) (i : T.Loc) := ∑ σ, ((M (i,σ)).card:ℝ)

def singleton (k : Key T K) (m : Multiset Arc) : Book T K :=
  fun j => if j=k then m else 0

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}

lemma print_apply : printAt d M i = ∑ σ, (M (i,σ)).map (stamp i σ d) := rfl

lemma mem_print : s ∈ printAt d M i ↔ ∃ σ E, E ∈ M (i,σ) ∧ stamp i σ d E = s := by
  simp only [print_apply,Multiset.mem_sum,mem_univ,true_and,Multiset.mem_map]

lemma include_print {E : Arc} {σ : Gal(K/ℚ)} (he : E ∈ M (i,σ)) :
    stamp i σ d E ∈ printAt d M i := mem_print.mpr ⟨_,_,he,rfl⟩

lemma print_singleton (m : Multiset Arc) :
    printAt d (singleton k m) i = if i=k.1 then m.map (stamp i k.2 d) else 0 := by
  rcases k with ⟨j,σ⟩
  by_cases hi : i=j
  · subst i
    rw [print_apply,sum_eq_single_of_mem σ (mem_univ _)]
    · simp [singleton]
    intro g _ hg
    simp [singleton,hg]
  · simp [print_apply,singleton,hi]

lemma amount_add : amount (M+N) i = amount M i + amount N i := by
  simp [amount,sum_add_distrib]

lemma pieces_add : pieces (M+N) i = pieces M i + pieces N i := by
  simp [pieces,sum_add_distrib]

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A lower capacity bound for arbitrary heights on the successive layers of a jet.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
lemma layer_bound (hs : s₀.1 ≤ b.shifts) (hn : n ≤ b.n)
    (hf : ∀ i < n, T.jet I s₀ (i+1) (f i) ≤ A) :
    ∑ i ∈ range n, (f i).area ≤ A.cap := by
  induction n generalizing A f with
  | zero => simpa using cap_nonneg A
  | succ n ih =>
    rw [sum_range_succ',← T.C.cap_add (P.eta s₀)]
    apply add_le_add
    · apply ih (f:=fun i => f (i+1)) (by omega)
      intro i hi
      rw [← T.cancel_any I s₀ (by omega : i+1+1 ≤ b.n)]
      exact T.C.star_mono _ (hf _ (by omega))
    · rw [← T.cap_one I hs]
      exact cap_mono (T.C.le_ker.mpr ⟨hf 0 (Nat.zero_lt_succ n),T.kill_one I hs _⟩)

lemma branch_add {β : Type} [Fintype β] (e : β → (K →+* ℂ_[p])) (he : Function.Injective e)
    (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hn : 2*n ≤ b.n)
    (hn' : 0 < n) (g : Strip b) :
    (univ.sup fun i => T.jet I (m,e i) n g).cap =
      ∑ i, (T.jet I (m,e i) n g).cap := by
  let : LinearOrder β := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D,hd⟩ := g.exists_on
  have h₀ : P.crossing univ (fun i => (m,e i)) (fun _ => n) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
    have hne := he.ne (mem_filter.mp hj).2.ne'
    simp [Prism.w,P.contact_unram hu m hne]
  have hi : Function.Injective (fun i => (m,e i)) :=
    fun _ _ h => he (congrArg Prod.snd h)
  have hg : g.High D (P.crossing univ (fun i => (m,e i)) (fun _ => n)) := by
    rw [h₀]
    exact ⟨hd,fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩
  have hx := T.cap_mixed_order I (fun _ _ => hm) (fun _ _ => hn) (fun _ _ => hn') hi.injOn hg
  rw [h₀,mul_zero,sub_zero,sum_mul] at hx
  exact hx.trans (sum_congr rfl fun i _ => (T.cap_any I (s:=(m,e i)) hm (by omega : n ≤ b.n) g).symm)

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Layer totals over disjoint frequency bands, including all branches.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}

def strata (s : Slot p K) (n : ℕ) (f : ℕ → Strip b) :=
  (range n).sup fun i => T.jet I s (i+1) (f i)
def chorus (e : δ → (K →+* ℂ_[p])) (m n : ℕ) (f : δ → ℕ → Strip b) :=
  univ.sup fun j => T.strata I (m,e j) n (f j)
def listing (e : δ → (K →+* ℂ_[p])) (m : α → ℕ) (n : ℕ) (f : α → δ → ℕ → Strip b) :=
  univ.sup fun i => T.chorus I e (m i) n (f i)

lemma strata_le (hn : n ≤ b.n) (hf : ∀ j < n, f j ≤ g) :
    T.strata I s₀ n f ≤ T.jet I s₀ n g :=
  Finset.sup_le fun _ hj => (T.jet_incr I _ (mem_range.mp hj) hn _).trans
    (T.jet_mono I _ _ (hf _ (mem_range.mp hj)))

lemma chorus_le {f : δ → ℕ → Strip b} (hn : n ≤ b.n)
    (hf : ∀ i j, j < n → f i j ≤ g) :
    T.chorus I e m n f ≤ T.block I m n g :=
  Finset.sup_le fun i _ => (T.strata_le I hn (hf i)).trans (T.jet_le_block I (m,e i) _ _)

lemma list_cap (he : Function.Injective e) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hm : ∀ i, m₀ i ≤ b.shifts) (hn : 2*n ≤ b.n) (hn' : 0 < n)
    (hf : ∀ i j k, k < n → f₀ i j k ≤ g₀ i)
    (hg : Pairwise fun i j => Disjoint (g₀ i) (g₀ j)) :
    ∑ i, ∑ j, ∑ k ∈ range n, (f₀ i j k).area ≤ (T.listing I e m₀ n f₀).cap := by
  have hl : n ≤ b.n := by omega
  unfold listing
  rw [T.additive_split (S:=univ) g₀ (fun i => T.chorus I e (m₀ i) n (f₀ i)) (fun i _ =>
    (T.chorus_le I hl (hf i)).trans (T.block_le I _ _ _)) (fun _ _ _ _ h => hg h)]
  refine sum_le_sum fun i _ => ?_
  unfold chorus
  rw [additive_down (A:=fun j => T.strata I (m₀ i,e j) n (f₀ i j)) (T.branch_add I e he hu (hm i) hn hn' (g₀ i))
    (fun j _ => T.strata_le I hl (hf i j))]
  exact sum_le_sum fun j _ => T.layer_bound I (s₀:=(m₀ i,e j)) (hm i) hl
    (fun k hk => Finset.le_sup (f:=fun k => T.jet I (m₀ i,e j) (k+1) (f₀ i j k)) (mem_range.mpr hk))

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
At low energy every translated piece lies below the same short literal tap.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}
  {Y : Type} [Finite Y] [Nonempty Y] {D₀ : Band} {t : ℝ}

lemma list_le (hn : n ≤ b.n) (hf : ∀ i j k, k < n → f₀ i j k ≤ g) :
    T.listing I e m₀ n f₀ ≤ T.F I g :=
  Finset.sup_le fun i _ =>
    (T.chorus_le I hn (hf i)).trans (T.block_le I _ _ _)

lemma low_list (hn : n ≤ b.n) (hf : ∀ i j k, k < n → f₀ i j k ≤ g)
    (hp : Period p D₀) (hg : g.Flat D₀ t) (hl : ∀ i, g.Low (threshold p (m₀ i))) :
    (T.listing I e m₀ n f₀).pull T.lit ≤
      (tap t).pull (down (pow_dvd_pow p.val hn)) := by
  rw [listing,pull_finset_sup]
  refine Finset.sup_le fun i _ => ?_
  rw [← T.lit_block I hp hg (hl i) hn]
  exact pull_mono _ (T.chorus_le I hn (hf i))

lemma low_price (hn : n ≤ b.n) (hf : ∀ i j k, k < n → f₀ i j k ≤ g)
    (hp : Period p D₀) (hg : g.Flat D₀ t) (hl : ∀ i, g.Low (threshold p (m₀ i)))
    (y : Y → 𝓞 K)
    (hy : (Read.tap (up t) (fun _ x => modO (p.val^n) (y x)) :
      Read L (fun _ => Env.atom I Y)).cost =
      scale u I (n * (Module.finrank ℚ K * (log p.val * t)))) :
    (((T.listing I e m₀ n f₀).pull T.lit).read (fun _ x => modO _ (y x))).cost =
      scale u I (T.listing I e m₀ n f₀).cap := by
  rw [← T.cap_lit (I:=I) ⟨D₀,hp,hg.onBand⟩ (T.list_le I (e:=e) (m₀:=m₀) hn hf)]
  refine cost_read_eq_of_le _ (T.low_list I hn hf hp hg hl) ?_
  rw [read_pull,cap_pull _ _ (surj_down _),cap_tap_prime K p n hg.1]
  have h : (fun (i : ι) x => down (pow_dvd_pow p.val hn) i (modO _ (y x))) =
      fun _ x => modO (p.val^n) (y x) := funext fun _ => funext fun _ => down_modO ..
  rw [h,BProbe.read,raw_tap hg.1,Probe.read_tap atom_typed]
  exact hy

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
A shallow list retains capacity in the presence of independent extra readings.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}
  {Y : Type} [Finite Y] [Nonempty Y] {D₀ : Band} {t : ℝ}
variable {V : Read L (fun _ => Env.atom I Y)}

variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]

lemma relative_le {A B : BProbe L I X} (f : ∀ i, Y → X i) (h : A ≤ B)
    (he : V.cost + scale u I B.cap ≤ (V ⊔ B.read f).cost) :
    V.cost + scale u I A.cap ≤ (V ⊔ A.read f).cost := by
  have hd : (V ⊔ B.read f).cost - (V ⊔ A.read f).cost ≤ scale u I (B.defect A) := by
    rw [sub_le_iff_le_add',scale_defect]
    exact ((Probe.read_ub atom_typed ..).sup_left V).cost
  rw [defect_of_ge h,map_sub] at hd
  have ha := he.trans (sub_le_iff_le_add'.mp hd)
  rw [← add_sub_assoc,le_sub_iff_add_le] at ha
  apply le_of_add_le_add_left (a:=scale u I B.cap)
  simpa only [add_assoc,add_comm,add_left_comm] using ha

def Split (V : Read L (fun _ => Env.atom I Y)) (p : Nat.Primes) (n : ℕ) (y : Y → 𝓞 K) :=
  ∀ t : ℝ, 0 ≤ t →
    V.cost + scale u I (n * (Module.finrank ℚ K * (log p.val * t))) ≤
    (V ⊔ Read.tap (up t) (fun _ x => modO (p.val^n) (y x))).cost

lemma low_over (hn : n ≤ b.n) (hf : ∀ i j k, k < n → f₀ i j k ≤ g)
    (hp : Period p D₀) (hg : g.Flat D₀ t) (hl : ∀ i, g.Low (threshold p (m₀ i)))
    {y : Y → 𝓞 K} (hy : Split I V p n y) :
    V.cost + scale u I (T.listing I e m₀ n f₀).cap ≤
      (V ⊔ ((T.listing I e m₀ n f₀).pull T.lit).read (fun _ x => modO _ (y x))).cost := by
  rw [← T.cap_lit (I:=I) ⟨D₀,hp,hg.onBand⟩ (T.list_le I (e:=e) (m₀:=m₀) hn hf)]
  refine relative_le I _ (T.low_list I hn hf hp hg hl) ?_
  rw [read_pull,cap_pull _ _ (surj_down _),cap_tap_prime K p n hg.1]
  have h : (fun (i : ι) x => down (pow_dvd_pow p.val hn) i (modO _ (y x))) =
      fun _ x => modO (p.val^n) (y x) := funext fun _ => funext fun _ => down_modO ..
  rw [h,BProbe.read,raw_tap hg.1,Probe.read_tap atom_typed]
  exact hy t hg.1

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Convexity of the total price of arbitrary joins of translated jets.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}
  {Y : Type} [Finite Y] [Nonempty Y] {D₀ : Band} {t : ℝ}
variable {V : Read L (fun _ => Env.atom I Y)}

variable {f₁ f₂ : α → δ → ℕ → Strip b}

def audition (e : δ → (K →+* ℂ_[p])) (m : α → ℕ) (n : ℕ) (f : α → δ → ℕ → Strip b)
    (y : Y → 𝓞 K) :=
  ((T.listing I e m n f).pull T.lit).read (fun _ x => modO _ (y x))

lemma audition_chord (y : Y → 𝓞 K)
    (hh : ∀ i j k, k < n → Strip.Chord t (f₀ i j k) (f₁ i j k) (f₂ i j k)) :
    Read.Interp t (T.audition I e m₀ n f₀ y) (T.audition I e m₀ n f₁ y)
      (T.audition I e m₀ n f₂ y) := by
  simp only [audition,read_pull,listing,chorus,strata,read_finset_sup]
  exact Read.interp_finset_sup fun i _ => Read.interp_finset_sup fun j _ =>
    Read.interp_finset_sup fun k hk =>
      T.curved_jet I (m₀ i,e j) (k+1) (hh i j k (mem_range.mp hk)) _

lemma audition_bot (y : Y → 𝓞 K) : T.audition I e m₀ n (fun _ _ _ => ⊥) y = ⊥ := by
  simp [audition,listing,chorus,strata,read_bot]

lemma audition_lower {y : Y → 𝓞 K} (hh : ∀ i j k, k < n → Strip.Chord t ⊥ (f₁ i j k) (f₂ i j k))
    (ht : 0 < t) (ht' : t ≤ 1) {a : ℝ}
    (h : V.cost + scale u I (t*a) ≤ (V ⊔ T.audition I e m₀ n f₂ y).cost) :
    V.cost + scale u I a ≤ (V ⊔ T.audition I e m₀ n f₁ y).cost := by
  have h₀ := T.audition_chord I (e:=e) (m₀:=m₀) (f₀:=fun _ _ _ => ⊥) y hh
  rw [T.audition_bot] at h₀
  have hd := h.trans (((Read.interp_refl t V).sup h₀).cost ⟨ht.le,ht'⟩)
  rw [sup_bot_eq,← smul_eq_mul,map_smul,sub_smul,one_smul] at hd
  by_contra! he
  apply (not_lt_of_ge hd)
  have h₁ := smul_lt_smul_of_pos_left he ht
  rw [smul_add] at h₁
  exact (add_lt_add_right h₁ (V.cost-t • V.cost)).trans_eq (by abel)

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Rectangular requests on a common period. All layers may have different heights.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}
  {Y : Type} [Finite Y] [Nonempty Y] {D₀ : Band} {t : ℝ}
variable {V : Read L (fun _ => Env.atom I Y)}
variable {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {H : ℝ}

def sheet (b : Budget p) (D : α → Band) (μ : α → δ → ℕ → ℝ) (t : ℝ) :=
  fun i j k => Strip.rect b (D i) (t * μ i j k)

structure Charted (D₀ : Band) (D : α → Band) (μ : α → δ → ℕ → ℝ) (H : ℝ)
    (n : ℕ) (b : Budget p) : Prop where
  period : Period p D₀
  within (i : α) : D i ≤ D₀
  apart : Pairwise fun i j => Disjoint (D i : Set ℝ) (D j : Set ℝ)
  top : 0 ≤ H
  bound (i : α) (j : δ) (k : ℕ) : k < n → μ i j k ∈ Set.Icc (0:ℝ) H
  energy : D₀.hi * H ≤ b.energy

namespace Charted
variable (h : Charted D₀ D₁ μ H n b)
include h
omit [Fintype α] [Fintype δ]

lemma base (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Strip.rect b D₀ (t*H)).Flat D₀ (t*H) := by
  apply Strip.rect_flat (mul_nonneg ht.1 h.top)
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.top ht.2)
    D₀.hi_pos.le) h.energy

lemma inside (ht : t ∈ Set.Icc (0:ℝ) 1) (i : α) :
    (Strip.rect b (D₁ i) (t*H)).Flat (D₁ i) (t*H) := by
  apply Strip.rect_flat (mul_nonneg ht.1 h.top)
  exact (mul_le_mul (Band.le_iff.mp (h.within i)).2 (mul_le_of_le_one_left h.top ht.2)
    (mul_nonneg ht.1 h.top) D₀.hi_pos.le).trans h.energy

lemma flat (ht : t ∈ Set.Icc (0:ℝ) 1) {i : α} {j : δ} {k : ℕ} (hk : k < n) :
    (sheet b D₁ μ t i j k).Flat (D₁ i) (t*μ i j k) := by
  obtain ⟨ha,hb⟩ := h.bound i j k hk
  apply Strip.rect_flat (mul_nonneg ht.1 ha)
  exact (mul_le_mul (Band.le_iff.mp (h.within i)).2
    ((mul_le_of_le_one_left ha ht.2).trans hb) (mul_nonneg ht.1 ha) D₀.hi_pos.le).trans h.energy

lemma fits (ht : t ∈ Set.Icc (0:ℝ) 1) (i : α) (j : δ) (k : ℕ) (hk : k < n) :
    sheet b D₁ μ t i j k ≤ Strip.rect b (D₁ i) (t*H) := by
  have hx := h.flat (i:=i) (j:=j) ht hk
  exact (Strip.le_rect (mul_nonneg ht.1 h.top)).mpr
    ⟨hx.onBand,fun r hr => (hx.ceil r hr).trans (mul_le_mul_of_nonneg_left
      (h.bound i j k hk).2 ht.1)⟩

lemma chord (ht : t ∈ Set.Icc (0:ℝ) 1) (i : α) (j : δ) (k : ℕ) (hk : k < n) :
    Strip.Chord t ⊥ (sheet b D₁ μ 1 i j k) (sheet b D₁ μ t i j k) := by
  refine ⟨ht,fun r _ => ?_⟩
  have hx := h.flat (i:=i) (j:=j) ht hk
  have hy := h.flat (i:=i) (j:=j) (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨one_pos.le,le_rfl⟩) hk
  by_cases hr : r ∈ D₁ i
  · simp [hx.of_mem hr,hy.of_mem hr]
  · simp [hx.onBand hr,hy.onBand hr]
end Charted

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Charge all rectangles by interpolating from the shallow part of the common period.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {s₀ : Slot p K} {m n : ℕ} {f : ℕ → Strip b} {A : BProbe L I T.X}
variable {δ : Type} [Fintype δ] {e : δ → (K →+* ℂ_[p])} {m₀ : α → ℕ}
  {f₀ : α → δ → ℕ → Strip b} {g₀ : α → Strip b}
  {Y : Type} [Finite Y] [Nonempty Y] {D₀ : Band} {t : ℝ}
variable {V : Read L (fun _ => Env.atom I Y)}
variable {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {H : ℝ}

open scoped Topology

lemma thin_enough (p : Nat.Primes) (D₀ : Band) (m₀ : α → ℕ) (H : ℝ) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∀ i, D₀.hi * (t*H) ≤ threshold p (m₀ i) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, D₀.hi * (t*H) ≤ threshold p (m₀ i) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Continuous (fun t : ℝ => D₀.hi * (t*H)) := by fun_prop
    exact (ht.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto.eventually
      (ge_mem_nhds (by simpa using threshold_pos p (m₀ i)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  exact (ht.and he).exists

lemma rectangle_price (h : Charted D₀ D₁ μ H n b)
    (he : Function.Injective e) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hm : ∀ i, m₀ i ≤ b.shifts) (hn : 2*n ≤ b.n) (hn' : 0 < n)
    {y : Y → 𝓞 K} (hy : Split I V p n y) :
    V.cost + scale u I (∑ i, ∑ j, ∑ k ∈ range n, (D₁ i).len * μ i j k) ≤
      (V ⊔ T.audition I e m₀ n (sheet b D₁ μ 1) y).cost := by
  obtain ⟨t,ht,hl⟩ := thin_enough p D₀ m₀ H
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  apply T.audition_lower I (h.chord ht') ht.1 ht.2
  have hg := h.base ht'
  have hf : ∀ i j k, k < n → sheet b D₁ μ t i j k ≤ Strip.rect b D₀ (t*H) := by
    intro i j k hk
    apply le_trans (h.fits ht' i j k hk)
    exact (Strip.le_rect hg.1).mpr
      ⟨(h.inside ht' i).onBand.mono (h.within i),(h.inside ht' i).ceil⟩
  refine le_trans ?_ (T.low_over I (e:=e) (m₀:=m₀) (by omega) hf h.period hg
    (fun i => (hg.onBand.low hg.ceil).mono (hl i)) hy)
  apply add_le_add_right
  apply (scale_le _ _).mpr
  refine le_trans ?_ (T.list_cap I he hu hm hn hn' (h.fits ht')
    (fun {i j} hij => (h.inside ht' i).onBand.disjoint (h.inside ht' j).onBand (h.apart hij)))
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k hk => ?_
  rw [(h.flat (i:=i) (j:=j) ht' (mem_range.mp hk)).area]
  exact le_of_eq (mul_left_comm ..)

end OAI.NumberTheory.Beal.Jets.Frame
end
