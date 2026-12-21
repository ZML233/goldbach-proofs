import Conjectures.Erdos.Oai14OrderTriple.Arrangement
import Conjectures.Erdos.Oai14OrderTriple.Pooled
import Conjectures.Erdos.Oai14OrderTriple.Sweep

/-
SPDX-License-Identifier: Apache-2.0
Move nominal arcs into one fundamental period at the sweep prime.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}

structure Fold (p : Nat.Primes) (F : α → Arc) (m₀ : α → ℕ) : Prop where
  fits (i : α) : m₀ i * log p.val ≤ (F i).x ∧
    (F i).endPt ≤ log p.val + m₀ i * log p.val
  disjoint : Pairwise fun i j => ¬ Overlaps p (F i) (F j)

def periodBand (p : Nat.Primes) (κ : ℝ) : Band :=
  ⟨exp (-log κ),exp (log p.val - log κ),exp_pos _,exp_lt_exp.mpr (by
    have h : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
    linarith)⟩

lemma is_period (p : Nat.Primes) (κ : ℝ) : Period p (periodBand p κ) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  simp only [Period,periodBand,sub_eq_add_neg,exp_add,exp_log hp]

def folded (v : FinPlace K) (κ : ℝ) (m : ℕ) (E : Arc) : Band :=
  (E.shift (-log (freq v κ m))).band

@[simp] lemma folded_len (v : FinPlace K) (κ : ℝ) (m : ℕ) (E : Arc) :
    (folded v κ m E).len = E.w := (E.shift _).band_len

lemma log_freq (v : FinPlace K) (hk : 0 < κ) (m : ℕ) :
    log (freq v κ m) = log κ + m * log v.resPrime.val := by
  have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [freq,log_mul hk.ne' (pow_ne_zero _ hp.ne'),log_pow]

omit [Fintype α] in
lemma Fold.within (h : Fold v.resPrime F m₀) (hk : 0 < κ) (i : α) :
    folded v κ (m₀ i) (F i) ≤ periodBand v.resPrime κ := by
  obtain ⟨hl,hr⟩ := h.fits i
  simp only [Band.le_iff,folded,periodBand,Arc.band,Arc.shift,Arc.endPt,log_freq v hk,
    exp_le_exp]
  unfold Arc.endPt at hr
  constructor <;> linarith

lemma folded_mem {E : Arc} {r : ℝ} (hk : 0 < κ) :
    r ∈ folded v κ m E ↔ freq v κ m*r ∈ E.band := by
  simp only [folded,Arc.shift_scale,Band.mem_scale,exp_neg,exp_log (freq_pos hk),
    div_inv_eq_mul,mul_comm r]

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Disjointness after projection and the conversion from physical to rescaled readings.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}

omit [Fintype α] in
lemma Fold.apart (h : Fold v.resPrime F m₀) (hk : 0 < κ) :
    Pairwise fun i j => Disjoint (folded v κ (m₀ i) (F i) : Set ℝ)
      (folded v κ (m₀ j) (F j) : Set ℝ) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun r hr hs => h.disjoint hij ?_
  have ha := (folded_mem hk).mp hr
  have hb := (folded_mem hk).mp hs
  have hp : 0 < r := lt_of_lt_of_le (folded v κ (m₀ i) (F i)).pos hr.1
  have h₁ := ((F i).band_log (mul_pos (freq_pos hk) hp)).mp ha
  have h₂ := ((F j).band_log (mul_pos (freq_pos hk) hp)).mp hb
  refine ⟨_,_,h₁.1,h₁.2,h₂.1,h₂.2,m₀ j,m₀ i,?_⟩
  rw [log_mul (freq_pos hk).ne' hp.ne',log_mul (freq_pos hk).ne' hp.ne',
    log_freq v hk,log_freq v hk]
  ring

omit [Fintype α] in
lemma Fold.chart {n : ℕ} {μ : α → Gal(K/ℚ) → ℕ → ℝ}
    (h : Fold v.resPrime F m₀) (hk : 0 < κ)
    (ht : 0 ≤ t) (hh : t ≤ H)
    (he : (periodBand v.resPrime κ).hi*H ≤ b.energy)
    (hd : ∀ i j k, k < n → μ i j k ∈ Set.Icc 0 (H-t)) :
    Jets.Frame.Charted (periodBand v.resPrime κ) (fun i => folded v κ (m₀ i) (F i))
      μ (H-t) n b := by
  exact ⟨is_period _ _,h.within hk,h.apart hk,sub_nonneg.mpr hh,hd,
    (mul_le_mul_of_nonneg_left (sub_le_self H ht) (periodBand v.resPrime κ).hi_pos.le).trans he⟩

lemma given_of_glows {x : W.Val (fun _ => Fin q → 𝓞 K)} {E : Arc} {τ : Gal(K/ℚ)}
    (hk : 0 < κ) (hg : Glows W T I (m,emb v τ) a E.band h x) (i : Fin q) :
    Given W T I (m,emb v τ) a (folded v κ m E) h (fun j w => x j w i) := by
  intro f hf hc
  exact hg f ⟨hc,fun _ _ hn => hf (mt (folded_mem hk).mp hn)⟩ i

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Conditions for pricing a finite list of marked arcs in one fundamental period.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}

structure Legal (p : Nat.Primes) (F : α → Arc) : Prop where
  stays (i : α) : ∃ k : ℕ, k * log p.val ≤ (F i).x ∧
    (F i).endPt ≤ log p.val + k * log p.val
  apart : Pairwise fun i j => ¬ Overlaps p (F i) (F j)

namespace Legal
omit [Fintype α]

lemma fold (h : Legal p F) : ∃ m₀, Fold p F m₀ := by
  choose m hm using h.stays
  exact ⟨m,hm,h.apart⟩

lemma of_lands {P₀ : ℕ → Nat.Primes} {n N r s : ℕ} {W L τ : ℝ}
    {Z : Slots K P₀ p n N W L τ}
    (h : ∀ i, Lands Z r s (F i)) (ha : Pairwise fun i j => ¬ Overlaps p (F i) (F j)) :
    Legal p F := by
  refine ⟨fun i => ?_,ha⟩
  obtain ⟨k,hk,hk'⟩ := (h i).circle
  have hn : 0 ≤ sector W r := (show sector W 0 = 0 by simp [sector]) ▸
    sector_mono Z.pos (Nat.zero_le r)
  exact ⟨k,(le_add_of_nonneg_left hn).trans hk,hk'.trans
    (add_le_add_left ((sector_mono Z.pos (min_le_right s N)).trans Z.cover) _)⟩

omit [Fintype β] in
lemma sum {G : β → Arc} (h : Legal p F) (k : Legal p G)
    (ha : ∀ i j, ¬ Overlaps p (F i) (G j)) : Legal p (Sum.elim F G) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · cases i with
    | inl i => exact h.stays i
    | inr i => exact k.stays i
  · cases i <;> cases j
    · exact h.apart (mt (congrArg Sum.inl) hij)
    · exact ha _ _
    · exact fun hh => ha _ _ hh.symm
    · exact k.apart (mt (congrArg Sum.inr) hij)
end Legal

lemma cast_norm {m : ℕ} (h : ¬ v.resPrime.val ∣ m) :
    ‖(m:ℂ_[v.resPrime])‖ = 1 := by
  have h' := (v.abv_eq_one_iff (m:𝓞 K)).mpr (by
    rw [FinPlace.natCast_mem]
    exact h)
  simpa using (emb_norm v 1 (m:K)).trans (by simpa using h')

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Reduce joint earnings to physical arc supplies and congruences at the auxiliary moduli.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}
variable {μ : α → Gal(K/ℚ) → ℕ → ℝ} {n : ℕ}
  {M : β → ℕ} {r₀ : β} {l : β → ℝ}
  {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}

def Serves (W : World Z.series) (I : Sector) (E : Arc) (τ : Gal(K/ℚ))
    (a n : ℕ) (h : ℝ) (x : W.Val (fun _ => 𝓞 K)) :=
  ∀ ⦃U : Prism v.resPrime K⦄ ⦃b : Budget v.resPrime⦄ ⦃T : Jets.Frame Z.series U b⦄,
    Ready T → 2*n ≤ b.n → ∀ m ≤ b.shifts, Given W T I (m,emb v τ) a (folded v κ m E) h x

def Offers (E : Bill Z.series (floorEnv P)) (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J)
    (t : ℝ) (F : α → Arc) (n : ℕ) (μ : α → Gal(K/ℚ) → ℕ → ℝ) :=
  ∀ (W : World Z.series) (z : W.Val (fun _ => Points P)), W.Sees E z →
    ∀ u r k, k < n → 0 < μ u r k →
      Serves W I (F u) r (k+1) n (t+μ u r k) (fun a w => row P B i j (z a w))

def yieldSum (F : α → Arc) (n : ℕ) (μ : α → Gal(K/ℚ) → ℕ → ℝ) :=
  ∑ u, ∑ r, ∑ k ∈ range n, (F u).w * μ u r k

lemma total_earn [∀ r, NeZero (M r)] (hlo : Jets.Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hc : ¬ v.resPrime.val ∣ m)
    (hp : Reached E R m i j t) (ht : 0 ≤ t) (hh : t ≤ h' j)
    (hn : 0 < n) (hd : ∀ u r k, k < n → μ u r k ∈ Set.Icc 0 (h' j-t))
    (hf : Legal v.resPrime F)
    (hl : ∀ r, 0 ≤ l r) (hz : l r₀ = 0) (hM : M r₀ = v.resPrime.val^n)
    (hpair : Pairwise (fun i j => (M i).Coprime (M j)))
    (hsize : ∀ σ, ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (M r : ℝ) ≤
        exp (len σ j+d-log m))
    (h : Offers E B i j t F n μ)
    (hs : ∀ (W : World Z.series) (z : W.Val (fun _ => Points P)), W.Sees E z →
      ∀ r, 0 < l r → m.Coprime (M r) ∧ t+l r ≤ h' j ∧
      W.At (up (t+l r)) (fun k w => modO (M r) (row P B i j (z k w)))) :
    Earns E R i j m d t ((∑ r, finrank ℚ K * (log (M r) * l r)) + yieldSum F n μ) := by
  obtain ⟨m₀,hm⟩ := hf.fold
  obtain ⟨U,hU⟩ := hlo v
  obtain ⟨b,T,hr,he,hb,hb'⟩ := available hU Z hk ((periodBand v.resPrime κ).hi*h' j)
    (univ.sup m₀) (2*n)
  have hshift (u : α) : m₀ u ≤ b.shifts := (le_sup (f:=m₀) (mem_univ u)).trans hb
  have h₁ := hm.chart hk ht hh he hd
  have h₂ := earns_joint (T:=T) hp (cast_norm hc) hshift hb' hn ht hh (emb_inj v)
    ((discr_norm v).trans hu) h₁ he hl hz hM hpair hsize (fun W z hz =>
      ⟨fun u r k h₀ h₁ => h W z hz u r k h₀ h₁ hr hb' _ (hshift u),hs W z hz⟩)
  simpa only [Saved,folded_len,yieldSum] using h₂

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
The sweep certificate when no auxiliary congruences are retained.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}
variable {μ : α → Gal(K/ℚ) → ℕ → ℝ} {n : ℕ}
  {M : β → ℕ} {r₀ : β} {l : β → ℝ}
  {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}

lemma plain_earn (hlo : Jets.Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hc : ¬ v.resPrime.val ∣ m)
    (hp : Reached E R m i j t) (ht : 0 ≤ t) (hh : t ≤ h' j)
    (hn : 0 < n) (hd : ∀ u r k, k < n → μ u r k ∈ Set.Icc 0 (h' j-t))
    (hf : Legal v.resPrime F)
    (hsize : ∀ σ, ModO.repConstant (RingOfIntegers.basis K) * (v.resPrime.val:ℝ)^n ≤
        exp (len σ j+d-log m))
    (h : Offers E B i j t F n μ) :
    Earns E R i j m d t (yieldSum F n μ) := by
  let M := fun _ : Unit => v.resPrime.val^n
  have hm : ∀ r, NeZero (M r) := fun _ => ⟨pow_ne_zero n v.resPrime.property.ne_zero⟩
  have hh' : Pairwise (fun i j => (M i).Coprime (M j)) :=
    fun _ _ hn => False.elim (hn (Subsingleton.elim _ _))
  have hs (σ : K →+* ℂ) : ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (M r:ℝ) ≤
      exp (len σ j+d-log m) := by simpa [M] using hsize σ
  have hu' := total_earn (M:=M) (l:=fun _ => 0) (r₀:=()) hlo hk hu hc hp ht hh hn hd hf
    (fun _ => le_rfl) rfl rfl hh' hs h (fun _ _ _ _ h => (lt_irrefl _ h).elim)
  simpa using hu'

omit [Fintype α] in
lemma Offers.of_const {δ : ℝ}
    (h : ∀ (W : World Z.series) (z : W.Val (fun _ => Points P)), W.Sees E z →
      ∀ u r k, k < n → 0 < μ u r k → Serves W I (F u) r (k+1) n δ
      (fun a w => row P B i j (z a w)))
    (hd : ∀ u r k, k < n → t+μ u r k ≤ δ) : Offers E B i j t F n μ := by
  intro W z hz u r k hk hp U b T hr hn m hm
  exact (h W z hz u r k hk hp hr hn m hm).mono (hd u r k hk)

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Linear combination and pivot cancellation for the physical readings.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}
variable {μ : α → Gal(K/ℚ) → ℕ → ℝ} {n : ℕ}
  {M : β → ℕ} {r₀ : β} {l : β → ℝ}
  {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}
variable {E₀ : Arc} {τ : Gal(K/ℚ)}

namespace Serves
lemma mono (hx : Serves W I E₀ τ a n h x) (hle : t ≤ h) : Serves W I E₀ τ a n t x :=
  fun _ _ _ hr hn _ hm => (hx hr hn _ hm).mono hle

lemma of_at (hx : W.Typed I x) (hy : W.At (up h) x) :
    Serves W I E₀ τ a n h x :=
  fun _ _ _ _ _ _ _ => Given.of_at hx hy

lemma smul (hx : Serves W I E₀ τ a n h x) (r : 𝓞 K) :
    Serves W I E₀ τ a n h (r • x) :=
  fun _ _ _ hr hn _ hm => (hx hr hn _ hm).smul r

lemma sub (hx : Serves W I E₀ τ a n h x) (hy : Serves W I E₀ τ a n h y) :
    Serves W I E₀ τ a n h (x-y) :=
  fun _ _ _ hr hn _ hm => (hx hr hn _ hm).sub (hy hr hn _ hm)

omit [Fintype J] in
lemma sum (S : Finset J) (f : J → W.Val (fun _ => 𝓞 K))
    (hf : ∀ i ∈ S, Serves W I E₀ τ a n h (f i)) :
    Serves W I E₀ τ a n h (∑ i ∈ S, f i) := by
  intro U b T hr hn m hm g hg hc
  refine World.supplies_full.mp (sum_supplies S f ?_)
  exact fun i hi => World.supplies_full.mpr (hf i hi hr hn m hm g hg hc)

lemma cancel {r : 𝓞 K} (hx : Serves W I E₀ τ a n h (r • x))
    (hu : ‖emb v τ r‖ = 1) (ha : a ≤ n)
    (ht : W.Typed I x) (hz : W.At 0 x) : Serves W I E₀ τ a n h x := by
  intro U b T hr hn m hm
  exact (hx hr hn m hm).cancel (by rw [U.ev_of]; exact hu) hm (by omega) ht hz

lemma zero : Serves W I E₀ τ a n h (0 : W.Val (fun _ => 𝓞 K)) := by
  simpa only [Finset.sum_empty] using
    (sum (W:=W) (I:=I) (E₀:=E₀) (τ:=τ) (a:=a) (n:=n) (h:=h)
      (∅ : Finset Unit) (fun _ => 0) (by simp))

lemma combine {f : J → W.Val (fun _ => 𝓞 K)} {c : J → 𝓞 K}
    (hf : ∀ i, c i ≠ 0 → Serves W I E₀ τ a n h (f i)) :
    Serves W I E₀ τ a n h (∑ i, c i • f i) := by
  refine sum _ _ fun i _ => ?_
  by_cases he : c i = 0
  · rw [he,zero_smul]
    exact zero
  · exact (hf i he).smul _

end Serves

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
A marked integral combination with unit last coefficient exposes the current transformed row.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Placement
variable {α β : Type} [Fintype α] [Fintype β] {p : Nat.Primes} {F : α → Arc} {m₀ : α → ℕ}
variable {μ : α → Gal(K/ℚ) → ℕ → ℝ} {n : ℕ}
  {M : β → ℕ} {r₀ : β} {l : β → ℝ}
  {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}
variable {E₀ : Arc} {τ : Gal(K/ℚ)}

variable {r : J → ℕ} {u : J → ℝ} {tag : J → Prop}

def Leads (v : FinPlace K) (τ : Gal(K/ℚ)) (B : Matrix J J (𝓞 K))
    (r : J → ℕ) (u : J → ℝ) (j : J) (tag : J → Prop) : Prop :=
  ∃ c : J → 𝓞 K, ‖emb v τ (c j)‖ = 1 ∧
    (∀ l, l ≠ j → c l ≠ 0 → r l < r j ∧ u j ≤ u l) ∧
    (∀ k, (c ᵥ* B) k ≠ 0 → tag k)

namespace Leads
lemma exposed (hp : Leads v τ B R.rank h' j tag)
    (ha : a ≤ n) (ho : ordered Z.series P R j i E)
    {z : W.Val (fun _ => Points P)} (hz : W.Sees E z)
    (hs : ∀ k, tag k → Serves W I E₀ τ a n (h' j) (fun l w => column P i (z l w) k)) :
    Serves W I E₀ τ a n (h' j) (fun l w => row P B i j (z l w)) := by
  obtain ⟨c,hc,hr,ht⟩ := hp
  let f := fun k l w => row P B i k (z l w)
  let g := fun k l w => column P i (z l w) k
  have he : (∑ k, c k • f k) = ∑ k, (c ᵥ* B) k • g k := by
    funext l w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,g,row]
    exact Matrix.dotProduct_mulVec c B (column P i (z l w))
  have hj : Serves W I E₀ τ a n (h' j) (∑ k, c k • f k) := by
    rw [he]
    exact Serves.combine (fun k hk => hs k (ht k hk))
  have hl : Serves W I E₀ τ a n (h' j) (∑ k ∈ univ.erase j, c k • f k) := by
    refine Serves.sum _ _ fun k hk => ?_
    by_cases he : c k = 0
    · rw [he,zero_smul]
      exact Serves.zero
    obtain ⟨h₀,h₁⟩ := hr k (mem_erase.mp hk).1 he
    have hm : W.At (up (h' k)) (f k) := (World.sees_tap.mp (hz.mono (ho k h₀))).2
    exact Serves.smul (Serves.mono (Serves.of_at (typed_row hz.assigns) hm) h₁) _
  have hu := hj.sub hl
  rw [sum_erase_eq_sub (mem_univ j),sub_sub_cancel] at hu
  exact hu.cancel hc ha (typed_row hz.assigns) (hz.assigns.zero.map (fun _ => row P B i j))
end Leads

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
A marked pivot persists when adjoining a second factor on either side.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
lemma left_leads {tag : J → Prop} (hp : Leads v τ B r u j tag) (C : Matrix A A (𝓞 K))
    (s : A → ℕ) (w : A → ℝ) (i : A) :
    Leads v τ (B ⊗ₖ C) (paired r s) (paired u w) (j,i) (fun y => tag y.1) := by
  obtain ⟨c,hc,hr,ht⟩ := hp
  refine ⟨fun y => if y.2 = i then c y.1 else 0,by simpa using hc,?_,?_⟩
  · rintro ⟨k,l⟩ hne h
    by_cases he : l = i
    · subst l
      obtain ⟨h₀,h₁⟩ := hr k (fun hk => hne (by rw [hk])) (by simpa using h)
      exact ⟨Nat.add_lt_add_right h₀ _,add_le_add_left h₁ _⟩
    · simp [he] at h
  · intro x h
    rw [act_left] at h
    exact ht x.1 (left_ne_zero_of_mul h)

lemma right_leads {tag : A → Prop} (hp : Leads v τ C s w i tag) (B : Matrix J J (𝓞 K))
    (r : J → ℕ) (u : J → ℝ) (j : J) :
    Leads v τ (B ⊗ₖ C) (paired r s) (paired u w) (j,i) (fun y => tag y.2) := by
  obtain ⟨c,hc,hr,ht⟩ := hp
  refine ⟨fun y => if y.1 = j then c y.2 else 0,by simpa using hc,?_,?_⟩
  · rintro ⟨k,l⟩ hne h
    by_cases he : k = j
    · subst k
      obtain ⟨h₀,h₁⟩ := hr l (fun hk => hne (by rw [hk])) (by simpa using h)
      exact ⟨Nat.add_lt_add_left h₀ _,add_le_add_right h₁ _⟩
    · simp [he] at h
  · intro x h
    rw [act_right] at h
    exact ht x.2 (right_ne_zero_of_mul h)

lemma leads_mono {tag tag' : J → Prop} {u' : J → ℝ} (h : Leads v τ B r u j tag)
    (hu : ∀ k, u j ≤ u k → u' j ≤ u' k) (ht : ∀ k, tag k → tag' k) :
    Leads v τ B r u' j tag' := by
  obtain ⟨c,hc,hr,hp⟩ := h
  exact ⟨c,hc,fun k he hn => (hr k he hn).imp_right (hu k),fun k h => ht k (hp k h)⟩

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Physical arc readings carried by the columns and assigned to pivot rows.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

structure Register (K : Type) [Field K] [NumberField K] (J α : Type) where
  arc : α → Arc
  tag : α → Gal(K/ℚ) → ℕ → J → Prop
  paid : α → Gal(K/ℚ) → ℕ → J → Prop

namespace Register
variable (L : Register K J α) (M : Register K A β)

def layer (j : J) (d : ℝ) (u : α) (σ : Gal(K/ℚ)) (k : ℕ) :=
  if L.paid u σ k j then d else 0

def discount (n : ℕ) (j : J) := yieldSum L.arc n (L.layer j 1)

omit [Fintype J] in
lemma yield_layer (n : ℕ) (j : J) (d : ℝ) :
    yieldSum L.arc n (L.layer j d) = d * L.discount n j := by
  simp only [discount,yieldSum,Finset.mul_sum,layer,mul_ite,mul_zero,mul_one]
  simp only [mul_comm d]

def Applies (v : FinPlace K) (n : ℕ) (X : RowData K J) :=
  ∀ u σ k j, k < n → L.paid u σ k j →
    Leads v σ X.mat X.rank X.depth j (L.tag u σ k)

def Supplies (v : FinPlace K) (n : ℕ) (P : J → Panel K q I) (H : ℝ) :=
  ∀ κ : ℝ, 0 < κ → ∀ (Z : ScaledModel v κ) (W : World Z.series)
    (z : W.Val (fun _ => Points P)), (∀ j, W.Sees ((P j).watch.read Z)
      (fun i w => z i w j)) → ∀ u σ k j, k < n → L.tag u σ k j →
      ∀ i : Fin q, Serves W I (L.arc u) σ (k+1) n H (fun a w => column P i (z a w) j)

def prod : Register K (J × A) (α ⊕ β) where
  arc := Sum.elim L.arc M.arc
  tag := Sum.elim (fun a σ k j => L.tag a σ k j.1) (fun a σ k j => M.tag a σ k j.2)
  paid := Sum.elim (fun a σ k j => L.paid a σ k j.1) (fun a σ k j => M.paid a σ k j.2)

omit [Fintype J] [Fintype A] in
lemma discount_prod (n : ℕ) :
    (L.prod M).discount n = paired (L.discount n) (M.discount n) := by
  funext j
  simp only [discount,yieldSum,Fintype.sum_sum_type,prod,layer,Sum.elim_inl,Sum.elim_inr,paired]
  rfl

end Register

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A tensor of paid pivots and the resulting physical readings during a sweep.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}

namespace Register
omit [Fintype α] [Fintype β] in
lemma Applies.prod (hl : L.Applies v n X) (hm : M.Applies v n Y) :
    (L.prod M).Applies v n (X.prod Y) := by
  rintro (a|a) σ k ⟨j,i⟩ hk hp
  · exact left_leads (hl a σ k j hk hp) Y.mat Y.rank Y.depth i
  · exact right_leads (hm a σ k i hk hp) X.mat X.rank X.depth j

omit [Fintype J] [Fintype α] in
lemma layer_depth (L : Register K J α) {t h : ℝ} (ht : t ≤ h) (j : J)
    (x : α) (σ : Gal(K/ℚ)) (k : ℕ) :
    L.layer j (h-t) x σ k ∈ Set.Icc 0 (h-t) := by
  unfold layer
  have := sub_nonneg.mpr ht
  split <;> simp [this]

omit [Fintype α] in
lemma offers (ha : L.Applies v n X) (hs : L.Supplies v n P H)
    {y : J → ℝ} {len : (K →+* ℂ) → J → ℝ} (R : Residual X.mat u y len) (hr : R.rank = X.rank)
    (hd : Respects X.depth u) (hk : 0 < κ)
    (hp : (survey P m H X.mat start).read Z ≤ E) (ho : ordered Z.series P R j i₀ E)
    (hi : start j ≤ u j) (hu : u j ≤ H) :
    Offers E X.mat i₀ j (start j) L.arc n (L.layer j (u j-start j)) := by
  refine Offers.of_const (δ:=u j) ?_ ?_
  · intro W z hz x σ k hk' hp'
    have hc : L.paid x σ k j := by by_contra h; simp [layer,h] at hp'
    have hlead : Leads v σ X.mat R.rank u j (L.tag x σ k) := by
      rw [hr]
      exact leads_mono (ha x σ k j hk' hc) (fun _ => hd) fun _ => id
    have hw := (survey_iff.mp (hz.mono hp)).1
    exact hlead.exposed (by omega) ho hz fun l hl =>
      (hs κ hk Z W z (fun i => (prior_iff.mp (hw i)).1) x σ k l hk' hl i₀).mono hu
  · intro x σ k _
    unfold layer
    split
    · exact le_of_eq (by ring)
    · simpa using hi
end Register

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A positive sweep over an arbitrary tensor basis using the assigned layer discounts.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}

variable [DecidableEq J]

structure Equipped (X : RowData K J) (L : Register K J α) (P : J → Panel K q I)
    (v : FinPlace K) (n m : ℕ) (H t d : ℝ) : Prop where
  valid : X.Valid
  legal : Legal v.resPrime L.arc
  applies : L.Applies v n X
  supplies : L.Supplies v n P H
  pos : 0 < n
  modulus : 0 < m
  coprime : ¬ v.resPrime.val ∣ m
  unram : v.abv (discr K) = 1
  lower : Jets.Lower K
  pure : ∀ j, (P j).watch.Pure
  nonnegative (σ : K →+* ℂ) (j : J) : 0 ≤ t+X.len σ j
  envelope : Envelope P (raised t X.size) d
  length (j : J) (σ : K →+* ℂ) : log m ≤ t+X.len σ j+d
  room (j : J) (σ : K →+* ℂ) : ModO.repConstant (RingOfIntegers.basis K) * (v.resPrime.val:ℝ)^n ≤
    exp (t+X.len σ j+d-log m)

lemma Equipped.survey (eq : Equipped X L P v n m H t d)
    (hk : 0 < κ) (hd : Respects X.depth u) (hs : ∀ j, 0 ≤ start j)
    (hi : ∀ j, start j ≤ u j) (hu : ∀ j, u j ≤ H) :
    Surveyed Z P (eq.valid.residual hd eq.nonnegative) m H d start
      (fun j => (u j-start j)*L.discount n j) ((survey P m H X.mat start).read Z) where
  modulus := eq.modulus
  prior := le_rfl
  size := eq.envelope
  length := eq.length
  pos := hs
  inc := hi
  ceiling := hu
  pays := by
    intro j i E he ho
    rw [← L.yield_layer n j (u j-start j)]
    exact plain_earn eq.lower hk eq.unram eq.coprime (reached_at he ho (hu j))
      (hs j) (hi j) eq.pos (fun x σ k _ => L.layer_depth (hi j) j x σ k)
      eq.legal (eq.room j) (Register.offers eq.applies eq.supplies _ rfl hd hk he ho (hi j) (hu j))

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The row predictor is additive across factors. The error is proportional to total raised depth.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}

def slope (X : RowData K J) (L : Register K J α) (n : ℕ) (j : J) :=
  (∑ σ, X.len σ j) - L.discount n j

def width (X : RowData K J) (L : Register K J α) (n m : ℕ) (t : ℝ) (j : J) :=
  finrank ℚ K * (t-log m) + slope X L n j

def toll (K : Type) [Field K] [NumberField K] (d : ℝ) :=
  (finrank ℚ K : ℝ) * (d+10)

omit [Fintype J] [Fintype A] in
lemma slope_prod (X : RowData K J) (L : Register K J α) (Y : RowData K A) (M : Register K A β)
    (n : ℕ) :
    slope (X.prod Y) (L.prod M) n = paired (slope X L n) (slope Y M n) := by
  funext j
  simp only [slope,RowData.prod,Register.discount_prod,paired,sum_add_distrib]
  ring

lemma due_simplify (I : Sector) (q n m : ℕ) (t d : ℝ) (X : RowData K J) (L : Register K J α)
    (start u : J → ℝ) :
    due K I q m (fun σ => raised t (X.len σ)) d start u (fun j => (u j-start j)*L.discount n j)
      = q*I.mass*∑ j, (u j-start j)*(width X L n m t j + toll K d) := by
  refine congrArg (q*I.mass*·) (sum_congr rfl fun j _ => ?_)
  simp only [raised,sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,
    width,toll,slope]
  ring

lemma Equipped.bound [DecidableEq J] (eq : Equipped X L P v n m H t d)
    (pr : Profiles) (C : PriceSystem K)
    (hd : Respects X.depth u) (hs : ∀ j, 0 ≤ start j)
    (hi : ∀ j, start j ≤ u j) (hu : ∀ j, u j ≤ H) :
    C.C.cost (Hall.survey P m H X.mat u) ≤ C.C.cost (Hall.survey P m H X.mat start) +
      q*I.mass * ∑ j, (u j-start j) * (width X L n m t j + toll K d) := by
  rw [← due_simplify]
  exact zero_sweep (R:=eq.valid.residual hd eq.nonnegative) pr C v eq.pure
    fun _ hk _ => eq.survey hk hd hs hi hu

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Convex dependence on the depths and invariance of a uniform depth under change of basis.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}

variable {y : J → ℝ}

lemma interpolate (C : PriceSystem K) (hs : t ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ j, y j ≤ (1-t)*start j + t*u j) :
    C.C.cost (survey P m H B y) ≤ (1-t)*C.C.cost (survey P m H B start) +
      t*C.C.cost (survey P m H B u) := by
  refine TestPrice.At.mix C.C_transfer hs ((Test.Mix.refl _ _).add ?_)
  exact Test.Mix.sum fun j _ => Test.Mix.sum fun _ _ => Test.Mix.run (hd j)

lemma cost_mono (C : PriceSystem K) (h : start ≤ u) :
    C.C.cost (survey P m H B start) ≤ C.C.cost (survey P m H B u) := by
  simpa using interpolate (P:=P) (B:=B) (m:=m) (H:=H) (y:=start) (start:=u) (u:=u) C
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (fun j => by simpa using h j)

lemma uniform_sample {x : W.Val (fun _ => Points P)} :
    Sampled W P x B (fun _ => t) ↔
      ∀ i : Fin q, W.At (up t) (fun a b => B *ᵥ column P i (x a b)) := by
  simp only [World.at_pi,Sampled]
  change (∀ j i, W.At (up t) (fun a b => form (B j) (sample P (x a b)) i)) ↔
    ∀ i j, W.At (up t) (fun a b => row P B i j (x a b))
  simp only [row_eq]
  exact forall_comm

lemma uniform_read [DecidableEq J] (P : J → Panel K q I)
    (hb : Function.Injective B.mulVec) (Z : ScaledModel v κ) :
    (survey P m H B (fun _ => t)).read Z = (survey P m H (1 : Matrix J J (𝓞 K)) (fun _ => t)).read Z := by
  refine Read.ext fun W x _ => ?_
  rw [survey_iff,survey_iff,uniform_sample,uniform_sample]
  simp only [Matrix.one_mulVec]
  exact and_congr_right' (forall_congr' fun _ =>
    ⟨fun h => h.of_factors (.of_forall fun _ _ _ he => hb he), fun h => h.map fun _ => B.mulVec⟩)

lemma uniform_cost [DecidableEq J] (C : PriceSystem K) (P : J → Panel K q I)
    (hb : IsUnit B) :
    C.C.cost (survey P m H B (fun _ => t)) = C.C.cost (survey P m H (1 : Matrix J J (𝓞 K)) (fun _ => t)) :=
  TestPrice.At.cost_congr C.C_transfer (uniform_read P (Matrix.mulVec_injective_of_isUnit hb))

end OrderTriple.Tensor
end
