import Conjectures.Erdos.Oai14Beal.JetBoundsPart03

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/JetBounds/{Jet,Tile}.lean
General order in the presence of adequate Witt length.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}

namespace Frame
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

lemma cap_block_any (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [block, ← (T.full I hm g).ker_pow hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq hj, T.loss_xi I hm]

lemma cancel_any (s : Slot p K) (hj : j+1 ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s (j+1) g) = T.jet I s j g := by
  rw [jet, ← Coeff.star_mul, pow_succ, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    block, ← T.C.star_mul _ (P.xi s.1), ← pow_succ, show b.n-(j+1)+1 = b.n-j by omega, jet, block]

lemma jet_incr (s : Slot p K) {l : ℕ} (hl : l ≤ j) (hj : j ≤ b.n) (g : Strip b) :
    T.jet I s l g ≤ T.jet I s j g := by
  induction j, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rw [← T.cancel_any I s hj]
    exact T.C.star_le (T.stable_jet I _ _ _) _

lemma ker_any (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor hj (by rw [← mul_pow, P.coeta_mul])).symm

lemma kill_any (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.ker_any I hs hj, Coeff.kill_ker]

lemma congr_any (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_any I hs hj g) hd)

lemma ker_succ (hs : s.1 ≤ b.shifts) (hj : j+1 ≤ b.n) (g : Strip b) :
    T.C.ker (P.eta s) (T.jet I s (j+1) g) = T.jet I s 1 g := by
  rw [T.one_eq_ker I hs]
  exact T.C.ker_interval (by rw [← T.one_eq_ker I hs]; exact T.jet_incr I s (by omega) hj g)
    (T.jet_le I s _ g)

lemma cap_any (hs : s.1 ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  induction j with
  | zero => simp [T.jet_zero I hs]
  | succ j ih =>
    rw [← T.C.cap_add (P.eta s), T.ker_succ I hs hj, T.cancel_any I s hj,
      T.cap_one I hs, ih (by omega), Nat.cast_succ, add_mul, one_mul]

lemma le_cap_star_any (hs : s.1 ≤ b.shifts) (hj : j ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  induction j with
  | zero => simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← T.C.cap_add (P.eta s), Coeff.star_swap,
      T.cancel_any I s hj]
    refine add_le_add (ih (by omega)) ?_
    rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
    refine cap_mono (T.C.le_ker.mpr ⟨T.C.star_mono _ (T.jet_incr I s (by omega) hj g), ?_⟩)
    rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

lemma unit_any (hs : s.1 ≤ b.shifts) (hj : j ≤ b.n)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_any I hs hj hn g)
  simp [T.cap_any I hs hj, Prism.w, ha]

variable {I}

theorem cost_tile_any (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (T.cap_block_any I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have jb : j ≤ b.n := hj
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val jb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl jb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, T.cap_block_any I hm hj,
    hf.area, hd.len]

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Arithmetic corrections and order addition at a multiplication gate.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Frame
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}
variable {W : World L} {x y : W.Val T.X} {j l : ℕ}

def scalarVal (W : World L) (q : P.R) : W.Val T.X := fun i _ => T.C.rep q i

lemma supply_scalar {A : BProbe L c.J T.X} {q : P.R}
    (hx : W.Supplies c (T.C.star q A) x) : W.Supplies c A (T.scalarVal W q * x) :=
  World.Supplies.image hx

lemma correct_any (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hx : W.Has (T.jet I s j f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.scalarVal W (P.eta s ^ j) * e := by
  rw [T.ker_any I hs hj, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.scalarVal W (P.eta s ^ j) * e, e, hx, h, (sub_add_cancel ..).symm⟩

lemma gate_add (hs : s.1 ≤ b.shifts) (hj : 2*(j+l) ≤ b.n)
    (hf : 0 < j → Strip.Gate a f ⊥ k) (hg : 0 < l → Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s j f).raw x)
    (hy : W.Has (T.jet a.right s l g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (j+l) k) (x*y) := by
  have hx₀ := hx.mono (floor _)
  have hy₀ := hy.mono (floor _)
  have hj' : 2*j ≤ b.n := by omega
  have hl' : 2*l ≤ b.n := by omega
  by_cases h : j = 0
  · subst j
    rw [zero_add]
    by_cases h : l = 0
    · subst l
      rw [T.jet_zero _ hs]
      exact World.supplies_bot_mul a.left_le a.right_le hx₀ hy₀
    obtain ⟨y',z,hy',hz,ey⟩ := T.correct_any hs hl' hy
    rw [ey, mul_add, mul_left_comm x (T.scalarVal W (P.eta s ^ l))]
    refine ((T.gate_F (hg (by omega)) ?_ hy').mono (T.jet_le _ _ _ _)).add (T.supply_scalar ?_)
    · rw [F_bot]; exact hx₀
    · rw [T.kill_any _ hs hl']
      exact World.supplies_bot_mul a.left_le a.right_le hx₀ hz
  obtain ⟨x',e,hx',he,ex⟩ := T.correct_any hs hj' hx
  have hp : W.Supplies (output a) (T.F a.mid k) (x'*y) :=
    T.gate_F (hf (by omega)) hx' (by rw [F_bot]; exact hy₀)
  rw [ex, add_mul, mul_assoc]
  refine (hp.mono (T.jet_le _ _ _ _)).add (T.supply_scalar ?_)
  by_cases h : l = 0
  · subst l
    rw [add_zero, T.kill_any _ hs hj']
    exact World.supplies_bot_mul a.left_le a.right_le he hy₀
  obtain ⟨y',z,hy',hz,ey⟩ := T.correct_any hs hl' hy
  have hq : W.Supplies (output a) (T.F a.mid k) (e*y') :=
    T.gate_F (hg (by omega)) (by rw [F_bot]; exact he) hy'
  rw [ey, mul_add, mul_left_comm e (T.scalarVal W (P.eta s ^ l))]
  refine (hq.mono ((T.C.star_le (T.stable_jet _ _ _ _) _).trans (T.jet_le _ _ _ _))).add
    (T.supply_scalar ?_)
  rw [← Coeff.star_mul, ← pow_add, T.kill_any _ hs hj]
  exact World.supplies_bot_mul a.left_le a.right_le he hz

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Transfer across a contact by expanding the correcting coefficient
into its Teichmüller part and an evaluation-kernel remainder.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Frame
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector) {s t : Slot p K} {j k : ℕ} {g : Strip b}

lemma kill_at_contact (hs : s.1 ≤ b.shifts) (hk : 2*k ≤ b.n) (hkj : k ≤ j)
    {a : P.R} (ha : P.ev s a ≠ 0) (hl : g.Low (((j+1-k : ℕ) : ℝ) * P.w s a)) :
    T.C.star (a ^ j) (T.jet I s k g) = ⊥ := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a := P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : P.ev s z ≠ 0 := he.trans_ne ha
  have hd : P.eta s ∣ (a-z) := by rw [← P.ker, map_sub, he, sub_self]
  conv_lhs => rw [← sub_add_cancel a z, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt k i with hi|hi
  · refine T.C.kill_dvd (T.kill_any I hs hk g) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hd _)) _) _
  have ht : P.isTeich (z^(j-i)) := P.teich_pow (P.isTeich_teich ..) _
  have nz : z^(j-i) ≠ 0 := by
    intro h
    exact pow_ne_zero _ hn (by rw [← map_pow,h,map_zero])
  have low : g.Low (P.w s (z^(j-i))) := by
    rw [P.w_pow,hw]
    exact hl.mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) (P.w_nonneg ..))
  refine T.C.kill_dvd (a := z^(j-i)) ?_ (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [T.jet_teich I s k ht nz, Strip.tilt_eq_bot low, jet_bot]

lemma transfer_any (hs : s.1 ≤ b.shifts) (ht : t.1 ≤ b.shifts)
    (hj : 2*j ≤ b.n) (hkj : k ≤ j) (hne : s ≠ t)
    (hl : g.Low (((j+1-k : ℕ) : ℝ) * P.w s (P.eta t))) :
    T.jet I s k g ≤ T.jet I t j g := by
  rw [T.ker_any I ht hj]
  exact T.C.le_ker.mpr ⟨T.jet_le _ _ _ _,
    T.kill_at_contact I hs (by omega) hkj (P.ev_eta_ne hne) hl⟩

lemma transfer_eq (hs : s.1 ≤ b.shifts) (ht : t.1 ≤ b.shifts)
    (hj : 2*j ≤ b.n) (hne : s ≠ t) (hl : g.Low (P.w s (P.eta t))) :
    T.jet I s j g = T.jet I t j g := by
  have hj' : j ≤ b.n := by omega
  refine eq_of_cap_le (T.transfer_any I hs ht hj le_rfl hne ?_) ?_
  · simpa using hl
  · rw [T.cap_any I hs hj', T.cap_any I ht hj']

section
variable {v : FinPlace K} [IsGalois ℚ K]
variable {P' : Prism v.resPrime K} {b' : Budget v.resPrime}
variable (U : Frame L P' b') {m : ℕ} {f : Strip b'}

lemma twist_order (hu : v.abv (discr K) = 1) (hs : m+1 ≤ b'.shifts)
    (τ : Gal(K/ℚ)) (hj : 2*j ≤ b'.n) (hkj : k ≤ j)
    (hl : f.Low (((j+1-k : ℕ) : ℝ)*threshold v.resPrime (m+1))) :
    U.jet I (m+1,emb v (twist v τ)) k f ≤ U.jet I (m,emb v τ) j f := by
  have hw : P'.w (m+1,emb v (twist v τ)) (P'.eta (m,emb v τ)) =
      threshold v.resPrime (m+1) := by
    rw [Prism.w, P'.contact_frob ((discr_norm v).trans hu) m _ _ (twist_spec v τ),
      cp_norm_p, Real.log_inv, neg_neg]
    rfl
  refine U.transfer_any I hs (by change m ≤ _; omega) hj hkj (by simp) ?_
  rwa [hw]

end
end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/JetBounds/Aligned.lean.
Contact loss for a finite family of slots of different orders.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable {α : Type*} {S : Finset α} {σ : α → Slot p K} {j : α → ℕ}
variable {a : P.R} {D : Band} {g : Strip b} {t : ℝ}

namespace Prism
variable (P)

def toll (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (a : P.R) :=
  ∑ i ∈ S, (j i : ℝ) * P.w (σ i) a

lemma toll_nonneg (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (a : P.R) :
    0 ≤ P.toll S σ j a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)

lemma teich_weighted (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (a : P.R)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ z c : P.R, P.isTeich z ∧ z ≠ 0 ∧ (∀ s, P.w s z = P.toll S σ j a) ∧
      (∏ i ∈ S, P.eta (σ i) ^ j i) ∣ z - a * c := by
  obtain ⟨z,c,hz,hn,hw,hd⟩ := P.common_teich (S.sigma (fun i => Finset.range (j i)))
    (fun v => σ v.1) 1 a (fun _ hi => ha _ (Finset.mem_sigma.mp hi).1)
  refine ⟨z,c,hz,hn,?_,?_⟩
  · intro s
    simpa [Finset.sum_sigma,toll] using hw s
  · simpa [Finset.prod_sigma] using hd

variable [LinearOrder α]

def crossing (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), (j i : ℝ) * P.w (σ i) (P.eta (σ k) ^ j k)

lemma crossing_nonneg (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) :
    0 ≤ P.crossing S σ j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)

lemma crossing_insert (σ : α → Slot p K) (j : α → ℕ) {x : α} (h : ∀ i ∈ S, x < i) :
    P.crossing (insert x S) σ j =
      P.crossing S σ j + P.toll S σ j (P.eta (σ x) ^ j x) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [crossing, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, crossing, toll,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]

end Prism
namespace Frame
variable (T : Frame L P b) (I : Sector)

def mixed (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (g : Strip b) :=
  S.sup fun i => T.jet I (σ i) (j i) g

lemma mixed_le (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (g : Strip b) :
    T.mixed I S σ j g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le _ _ _ _

lemma stable_mixed (S : Finset α) (σ : α → Slot p K) (j : α → ℕ) (g : Strip b) :
    (T.mixed I S σ j g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

lemma loss_any_le {s : Slot p K} {l : ℕ} (hs : s.1 ≤ b.shifts) (hj : l ≤ b.n)
    (ha : P.ev s a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.jet I s l g) ≤ D.width * (l * P.w s a) := by
  rw [Coeff.loss, T.cap_any I hs hj]
  refine (sub_le_sub_left (T.le_cap_star_any I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

lemma loss_mixed_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * j i ≤ b.n)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.mixed I S σ j g) ≤ D.width * P.toll S σ j a := by
  rw [Prism.toll, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => T.loss_any_le I (hs i hi)
      (by have := hj i hi; omega) (ha i hi) hg)

lemma complement_mixed (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * j i ≤ b.n)
    (hj₀ : ∀ i ∈ S, 0 < j i) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.toll S σ j a + P.toll S σ j c = (∑ i ∈ S, (j i : ℝ)) * P.toll S σ j a ∧
      ∀ g, T.C.star (a*c) (T.mixed I S σ j g) = T.mixed I S σ j (g.tilt (P.toll S σ j a)) := by
  obtain ⟨z,c,hz,hn,hw,hd⟩ := P.teich_weighted S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j i ∣ z - a*c :=
    (Finset.dvd_prod_of_mem (fun k => P.eta (σ k) ^ j k) hi).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (hj₀ i hi).ne').trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c,hc,?_,?_⟩
  · rw [Prism.toll, Prism.toll, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_add, ← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact congrArg _ (hw _)
  · intro g
    rw [mixed, Coeff.star_finset_sup, mixed]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.congr_any I (hs i hi) (hj i hi) (dvd i hi), T.jet_teich I _ _ hz hn, hw]

lemma loss_mixed_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * j i ≤ b.n)
    (hj₀ : ∀ i ∈ S, 0 < j i) (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.mixed I S σ j g).cap = (∑ i ∈ S, (j i : ℝ)) * g.area - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.toll S σ j a)) :
    T.C.loss a (T.mixed I S σ j g) = D.width * P.toll S σ j a := by
  obtain ⟨c,hc,eq,star⟩ := T.complement_mixed I hs hj hj₀ ha
  have hn := P.toll_nonneg S σ j a
  apply (T.loss_mixed_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.toll S σ j c)
  calc
    _ = T.C.loss (a*c) (T.mixed I S σ j g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, Strip.area_sub_tilt_eq
          (hg.mono (le_add_of_nonneg_left ht)) hn, mul_left_comm, mul_comm D.width]
    _ ≤ _ := (T.C.loss_mul (T.stable_mixed I _ _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_mixed_le I hs hj hc hg.1))

lemma peel_mixed [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hj : 2 * j x ≤ b.n) (S : Finset α) (g : Strip b) :
    (T.mixed I (insert x S) σ j g).cap =
      (T.C.star (P.eta (σ x)^j x) (T.mixed I S σ j g)).cap + j x * g.area := by
  have he : T.mixed I (insert x S) σ j g =
      T.jet I (σ x) (j x) g ⊔ T.mixed I S σ j g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^j x), T.C.ker_interval ?_ (T.mixed_le _ _ _ _ _),
    ← T.ker_any I hx hj, T.cap_any I hx (by omega : j x ≤ b.n), he,
    Coeff.star_sup, T.kill_any I hx hj, bot_sup_eq]
  rw [he, ← T.ker_any I hx hj]
  exact le_sup_left

variable [LinearOrder α]

lemma cap_mixed_order (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * j i ≤ b.n)
    (hj₀ : ∀ i ∈ S, 0 < j i) (inj : Set.InjOn σ S) (hg : g.High D (P.crossing S σ j)) :
    (T.mixed I S σ j g).cap = (∑ i ∈ S, (j i : ℝ)) * g.area - D.width * P.crossing S σ j := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [mixed, Prism.crossing]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have prec := fun i hi => hj i (sub hi)
    have pos := fun i hi => hj₀ i (sub hi)
    have ih' g := @ih g shifts prec pos (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j x) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.crossing_insert σ j hx] at hg ⊢
    rw [T.peel_mixed I (hs x mx) (hj x mx), Coeff.cap_star,
      T.loss_mixed_of I shifts prec pos (P.crossing_nonneg ..) ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.toll_nonneg ..))), Finset.sum_insert nx]
    ring

lemma cap_star_mixed_order (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * j i ≤ b.n)
    (hj₀ : ∀ i ∈ S, 0 < j i) (inj : Set.InjOn σ S)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (P.crossing S σ j + P.toll S σ j a)) :
    (T.C.star a (T.mixed I S σ j g)).cap =
      (∑ i ∈ S, (j i : ℝ)) * g.area - D.width * (P.crossing S σ j + P.toll S σ j a) := by
  rw [Coeff.cap_star, T.loss_mixed_of I hs hj hj₀ (P.crossing_nonneg ..)
    (fun _ => T.cap_mixed_order I hs hj hj₀ inj) ha hg,
    T.cap_mixed_order I hs hj hj₀ inj (hg.mono (le_add_of_nonneg_right (P.toll_nonneg ..))),
    mul_add D.width, sub_add_eq_sub_sub]

end Frame
end OAI.NumberTheory.Beal.Jets
end
