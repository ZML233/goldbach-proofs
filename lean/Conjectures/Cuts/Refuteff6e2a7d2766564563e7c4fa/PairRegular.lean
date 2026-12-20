import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.MaskCounts
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ResidueCount

/-! Uniform counts for the low-prime part of the simultaneous sieve. -/

namespace GN06.EdgeCorrelation
open GN06.EdgeFourier GN06.ResidueMask Finset

noncomputable section
variable {M k N q r : ℕ} {F G : ℤ → ℝ} {L B w δ : ℝ} {t : ℤ}

namespace Pair
variable {T : Pair}

def Regular (T : Pair) (M k N : ℕ) (F G : ℤ → ℝ) (t : ℤ) : Prop :=
  t ∈ T.H ∧ t ∉ T.irregular M k N F G


theorem Regular.masked (h : T.Regular M k N F G t)
    (hq : 0 < q) (hu : q ≤ k^20) (hr : r < q) :
    |corr T.I T.J (keep q r (progression M T.r₁ F)) (progression M T.r₂ F) t - corr T.I T.J (keep q r (progression M T.r₁ G)) (progression M T.r₂ G) t| * (k:ℝ)^21 ≤ N := by
  by_contra! he
  apply h.2
  refine mem_biUnion.mpr ⟨q-1,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨r,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hq]
  exact mem_filter.mpr ⟨h.1,he⟩

theorem Regular.total (h : T.Regular M k N F G t) (hk : 0 < k) :
    |corr T.I T.J (progression M T.r₁ F) (progression M T.r₂ F) t - corr T.I T.J (progression M T.r₁ G) (progression M T.r₂ G) t| * (k:ℝ)^21 ≤ N := by
  have he : ∀ f, keep 1 0 f = f := by
    intro f
    funext x
    simp [keep]
  simpa only [Nat.cast_zero,he] using
    h.masked (q := 1) (r := 0) (by decide) (Nat.pow_pos hk) (by decide)

theorem Regular.adequate (h : T.Regular M k N F G t) (hk : 0 < k)
    (hb : T.Good M k N F G δ) : t ∉ T.faulty M k N F := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hm := lower_from_model hk'
    (le_self_pow₀ (show (1:ℝ) ≤ k by exact_mod_cast hk) (by decide : 21 ≠ 0))
    (hb.lower t h.1) (h.total hk)
  exact fun hh => (not_lt.mpr ((div_le_iff₀ hk').mpr hm)) (mem_filter.mp hh).2

theorem Regular.count (h : T.Regular M k N F G t) (hk : 0 < k)
    (hI : T.I = Icc 0 ((N:ℤ)-1)) (hq : 0 < q) (hn : q ≤ N) (hu : q ≤ k^20) (hr : r < q)
    (hL : 0 < L) (hL' : L ≤ (k:ℝ)^21)
    (hl : 2*((N:ℝ)/L) ≤ corr T.I T.J (progression M T.r₁ G) (progression M T.r₂ G) t)
    (hg : ∀ x ∈ T.I, 0 ≤ (progression M T.r₁ G) x ∧ (progression M T.r₁ G) x ≤ B)
    (hg' : ∀ y ∈ T.J, 0 ≤ (progression M T.r₂ G) y ∧ (progression M T.r₂ G) y ≤ B)
    (hw : 0 < w) (hf : ∀ x ∈ T.I, (progression M T.r₁ F) x ≠ 0 → w ≤ (progression M T.r₁ F) x ∧ (progression M T.r₁ F) x ≤ 3*w)
    (hf' : ∀ y ∈ T.J, (progression M T.r₂ F) y ≠ 0 → w ≤ (progression M T.r₂ F) y ∧ (progression M T.r₂ F) y ≤ 3*w) :
    ((slice (T.choices M F t) q r).card:ℝ) * q ≤
      (T.choices M F t).card * (9*L*(2*B^2+1)) := by
  have hs : (slice T.I q r).card * q ≤ 2*N := by
    rw [hI]
    exact ResidueMask.size hq hn _
  have hu' : q ≤ k^21 := hu.trans (Nat.pow_le_pow_right hk (by decide))
  exact proportion hw hL (lower_from_model hL hL' hl (h.total hk))
    (full_upper hf hf' hw)
    (masked_lower hw (fun x hx hh => (hf x hx hh).1) (fun y hy hh => (hf' y hy hh).1))
    (upper_from_model hu' (model_bound hg hg' hs) (h.masked hq hu hr))

end Pair

section
variable {ι : Type*} {E : Finset ι} {T : ι → Pair}

def excluded (E : Finset ι) (T : ι → Pair) (M k N : ℕ) (F G : ℤ → ℝ) :=
  combine E (fun i => (T i).irregular M k N F G) (fun i => (T i).difference M)

theorem excluded_card (hk : 2 ≤ k) (hn : 2*k^132 ≤ N)
    (hδ : δ * (k:ℝ)^132 ≤ N) (he : E.card ≤ k)
    (h : ∀ a ∈ E, (T a).Good M k N F G δ) :
    (excluded E T M k N F G).card * k^132 ≤ N := by
  have hn' : 0 < N :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < k))) hn
  exact combine_card hk hn he (fun i hi => (h i hi).irregular_budget hk hn' hδ)
    (fun i => (T i).difference M)

theorem regular_of_allowed {a : ι} (ha : a ∈ E) (ht : t ∈ (T a).H)
    (hout : (T a).difference M t ∉ excluded E T M k N F G) :
    (T a).Regular M k N F G t :=
  ⟨ht,outside (A := fun i => (T i).irregular M k N F G)
    (P := fun i => (T i).difference M) ha hout⟩

end
end
end GN06.EdgeCorrelation
