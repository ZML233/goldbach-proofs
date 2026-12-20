import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.FinishBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Local
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Reset

/-!
Translate every source by the common CRT solution. The local low-state
closures transport inequalities to sets of high destinations. The final
layer is only needed as a set of witnesses to nonnegative potential.
-/

namespace Drift

open Finset Filter

namespace Ladder

variable {n X y p t : ℕ} {A D : Finset ℕ}

def shift (X : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun y => X+y)

theorem shift_factors (hX : 210 ∣ X) (hy : y.Coprime 105) :
    (X+y) % 105 = y % 105 ∧ (X+y).Coprime 105 := by
  have hz : X % 105 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 105 ∣ 210) hX)
  have hm : (X+y) % 105 = y % 105 := by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod]
  refine ⟨hm, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hy

theorem high (hX : 210 ∣ X) (ho : y % 2 = 1) (hlo : p+20 ≤ y)
    (hhi : X+y+p+20 ≤ n) (hf : (X+y).minFac = p ∧ (n-(X+y)).minFac = p) :
    High n (X+y) p := by
  have he : X % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 210) hX)
  have hodd : (X+y) % 2 = 1 := by rw [Nat.add_mod, he, ho]
  have hp : p % 2 = 1 := by
    have hd : p ∣ X+y := hf.1 ▸ Nat.minFac_dvd (X+y)
    apply Nat.mod_two_ne_zero.mp
    intro h
    have : (X+y) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)
    omega
  exact ⟨hf.1, hf.2, hodd, hp, by omega, hhi⟩

theorem arms (hn : 105 ∣ n) (he : Even n) (hX : 210 ∣ X) (hh : High n (X+y) p)
    (hy : y.Coprime 105) (hp : p % 105 = Local.residue y) (hlo : p+20 ≤ y)
    (hl : Lft y p ⊆ A) (hr : R y p ⊆ D) :
    Arms n (shift X A) (shift X D) (X+y) := by
  obtain ⟨hmod, hc⟩ := shift_factors hX hy
  obtain ⟨hres, hright, hleft⟩ := Local.congr hmod
  apply hh.arms
  · intro d hd
    apply (Local.left_stable hn (even_iff_two_dvd.mp he) hc (hp.trans hres.symm)
      hh.odd hh.oddp hh.lo hh.hi hd).mono
    intro z hz
    rw [hleft] at hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    have hu' : y-p-11+u ∈ A := hl (mem_image_of_mem _ hu)
    exact mem_image.mpr ⟨_, hu', by omega⟩
  · intro d hd
    apply (Local.right_stable n (X+y) p hd).mono
    intro z hz
    rw [hright] at hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    have hu' : y+p-11+u ∈ D := hr (mem_image_of_mem _ hu)
    exact mem_image.mpr ⟨_, hu', by omega⟩

theorem over (ht : 1 ≤ t) (hk : Nat.log 2 n ≤ 2^(10*t^2)) :
    (Nat.log 2 n)^3 + 2 < 3 * 2^(64*t^2-1) := by
  have ht2 : 1 ≤ t^2 := Nat.pow_pos ht
  have hcube := Nat.pow_le_pow_left hk 3
  rw [← Nat.pow_mul] at hcube
  have hpow : 2^((10*t^2)*3) ≤ (2:ℕ)^(64*t^2-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 1 < (2:ℕ)^(64*t^2-1) := by
    exact Nat.pow_lt_pow_right (n := 64*t^2-1) (m := 0) (by decide) (by omega)
  omega

theorem refute (ht : 1 ≤ t) (hr : Realizable t) (hl : Ladder t) : ¬ Frozen := by
  let L := 64*t^2
  have ht2 : 1 ≤ t^2 := Nat.pow_pos ht
  have hL : 0 < L := by unfold L; omega
  obtain ⟨S, p, v, hstart, hcard, hy, hp, hinj, hdistinct, hv, hres, hlo, hfirst, hturn⟩ := hl
  let A := (range L).biUnion S
  obtain ⟨n, X, hn, he, hd, hX, _, hroom, hk, hf⟩ :=
    hr A p v hcard hy hp hinj hdistinct hv
  have hsource {i y : ℕ} (hi : i < L) (hy : y ∈ S i) : y ∈ A :=
    mem_biUnion.mpr ⟨i, mem_range.mpr hi, hy⟩
  have hhigh (y : ℕ) (ha : y ∈ A) : High n (X+y) (p y) := by
    obtain ⟨hs, ho, _⟩ := hy y ha
    have hlower := hlo y ha
    have hupper := (hp y ha).2.2
    exact high hX ho hlower (by omega) (hf y ha)
  have harmonic (y : ℕ) (ha : y ∈ A) {U V : Finset ℕ} (hu : Lft y (p y) ⊆ U)
      (hv' : R y (p y) ⊆ V) : Arms n (shift X U) (shift X V) (X+y) :=
    arms hd he hX (hhigh y ha) (hy y ha).2.2 (hres y ha) (hlo y ha) hu hv'
  have hreset : Reset n L (fun i => shift X (S i)) := by
    apply Reset.of_arms
    · exact hstart.image _
    · intro i hi x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (hhigh y (hsource hi hy)).valid
    · intro i hi x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (hhigh y (hsource hi hy)).bad
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact harmonic y (hsource hL hy) (hfirst y hy).2 (hfirst y hy).1
    · intro i hi hiL x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rcases hturn i hi hiL y hy with ⟨hr, hl⟩ | ⟨hl, hr⟩
      · exact Or.inl (harmonic y (hsource hiL hy) hl hr)
      · exact Or.inr (harmonic y (hsource hiL hy) hl hr)
  exact hreset.refute hL hn he (over ht hk)

end Ladder

theorem finish : ∀ᶠ t : ℕ in atTop, Realizable t → Ladder t → ¬ Frozen :=
  (eventually_ge_atTop 1).mono fun _ ht => Ladder.refute ht

end Drift
