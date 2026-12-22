import Mathlib

/- For a finite set of places, p(B+1)/B is small at p and large
at infinity and every other selected place, where B is the product
of the other primes. Its powers give interpolation weights. -/
namespace PrimeMixer
open Filter Finset
open scoped Topology

variable {K : Type*} [NormedField K]

lemma unitWeight (x : K) (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => (1+x^n)⁻¹) atTop (𝓝 1) := by
  have t := (tendsto_const_nhds (x:=(1:K))).add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  simpa using t.inv₀ (by simp)

lemma mute (x : K) (ne : x ≠ 0) (h : ‖x⁻¹‖ < 1) :
    Tendsto (fun n : ℕ => (1+x^n)⁻¹) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul (unitWeight _ h)
  rw [zero_mul] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [inv_pow,← mul_inv, mul_add,mul_one,mul_inv_cancel₀ (pow_ne_zero _ ne),add_comm]

abbrev Pr := Nat.Primes
local instance fact (p : Pr) : Fact p.val.Prime := ⟨p.prop⟩
def others (S : Finset Pr) (p : Pr) := ∏ r ∈ S.erase p, r.val
def base (S : Finset Pr) (p : Pr) : ℚ := ((p.val * (others S p+1) : ℕ):ℚ) / others S p
variable (S : Finset Pr)

lemma pos (p : Pr) : 0 < others S p := prod_pos fun r _ => r.prop.pos

lemma nonzero (p : Pr) : base S p ≠ 0 := by
  have := pos S p
  have := p.prop.pos
  unfold base
  positivity

lemma peak (p : Pr) : ‖(base S p : ℚ_[p.val])‖ < 1 := by
  have e : p.val.Coprime (others S p) := Nat.coprime_prod_right_iff.mpr fun q h =>
    (Nat.coprime_primes p.prop q.prop).mpr (fun e => (mem_erase.mp h).1 (Subtype.ext e.symm))
  unfold base
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,norm_div,
    Padic.norm_natCast_eq_one_iff.mpr e,div_one,Padic.norm_natCast_lt_one_iff]
  exact dvd_mul_right ..

lemma low (p q : Pr) (hq : q ∈ S) (ne : p ≠ q) :
    ‖(base S p : ℚ_[q.val])⁻¹‖ < 1 := by
  have hd : q.val ∣ others S p :=
    dvd_prod_of_mem (fun r : Pr => r.val) (mem_erase.mpr ⟨ne.symm,hq⟩)
  have e : q.val.Coprime (p.val * (others S p+1)) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes q.prop p.prop).mpr (fun e => ne (Subtype.ext e.symm))
    · rw [q.prop.coprime_iff_not_dvd,Nat.dvd_add_right hd]
      exact q.prop.not_dvd_one
  unfold base
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,inv_div,norm_div,
    Padic.norm_natCast_eq_one_iff.mpr e, div_one,Padic.norm_natCast_lt_one_iff]
  exact hd

lemma arch (p : Pr) : ‖(base S p : ℝ)⁻¹‖ < 1 := by
  have posp := p.prop.pos
  have h : others S p < p.val*(others S p+1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ posp)
  unfold base
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,inv_div,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),div_lt_one (by positivity)]
  exact_mod_cast h

end PrimeMixer

namespace PrimeMixer
open Filter Finset
open scoped Topology
local instance primeFact (p : Pr) : Fact p.val.Prime := ⟨p.prop⟩

def blend (S : Finset Pr) (a : Pr → ℚ) (b : ℚ) (n : ℕ) : ℚ :=
  b + ∑ p ∈ S, (1 + base S p ^ n)⁻¹ * (a p-b)

variable (S : Finset Pr) (a : Pr → ℚ) (b : ℚ)

lemma realLim : Tendsto (fun n => (blend S a b n : ℝ)) atTop (𝓝 (b:ℝ)) := by
  have h (p : Pr) (_ : p ∈ S) : Tendsto (fun n : ℕ =>
      ((1+(base S p:ℝ)^n)⁻¹ * (a p-b))) atTop (𝓝 (0:ℝ)) := by
    have ne : (base S p:ℝ) ≠ 0 := by exact_mod_cast nonzero S p
    simpa using (mute _ ne (arch S p)).mul_const ((a p:ℝ)-b)
  simpa [blend] using (tendsto_const_nhds (x:=(b:ℝ))).add (tendsto_finsetSum S h)

lemma primeLim (q : Pr) (hq : q ∈ S) :
    Tendsto (fun n => (blend S a b n : ℚ_[q.val])) atTop (𝓝 (a q:ℚ_[q.val])) := by
  have h (p : Pr) (_ : p ∈ S) : Tendsto (fun n : ℕ =>
      ((1+(base S p:ℚ_[q.val])^n)⁻¹ * (a p-b))) atTop
        (𝓝 (if p = q then (a q:ℚ_[q.val])-b else 0)) := by
    by_cases e : p = q
    · subst p
      simpa using (unitWeight _ (peak S q)).mul_const ((a q:ℚ_[q.val])-b)
    · have ne : (base S p:ℚ_[q.val]) ≠ 0 := by exact_mod_cast nonzero S p
      simpa [e] using (mute _ ne (low S p q hq e)).mul_const ((a p:ℚ_[q.val])-b)
  simpa [blend,hq] using (tendsto_const_nhds (x:=(b:ℚ_[q.val]))).add (tendsto_finsetSum S h)

end PrimeMixer

open PrimeMixer Filter Set in
theorem Conjectures.Bsd.ClosureEs03DenseRangeRatBase : (by classical exact letI : (∀ p : Nat.Primes, Fact (Nat.Prime p.val)) := fun p => ⟨p.prop⟩; DenseRange (fun (x : ℚ) => (fun p : Nat.Primes => algebraMap ℚ (ℚ_[p.val]) x, algebraMap ℚ ℝ x))) := by
  classical
  letI : ∀ p : Nat.Primes, Fact p.val.Prime := fun p => ⟨p.prop⟩
  change DenseRange (fun x : ℚ => (fun p : Pr => (x : ℚ_[p.val]), (x : ℝ)))
  rintro ⟨z,y⟩
  apply mem_closure_iff_nhds.mpr
  intro N hN
  obtain ⟨u,hu,v,hv,sub⟩ := mem_nhds_prod_iff.mp hN
  rw [nhds_pi] at hu
  obtain ⟨S,t,m,st⟩ := Filter.mem_pi'.mp hu
  have ex (p : Pr) : ∃ a : ℚ, (a:ℚ_[p.val]) ∈ interior (t p) := by
    obtain ⟨_,ha,a,rfl⟩ := mem_closure_iff_nhds.mp (Padic.denseRange_ratCast p.val (z p)) _ (interior_mem_nhds.mpr (m p))
    exact ⟨a,ha⟩
  choose a ha using ex
  obtain ⟨_,hb,b,rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast y) _ (interior_mem_nhds.mpr hv)
  have good : ∀ᶠ n in atTop, ∀ p ∈ S, (blend S a b n:ℚ_[p.val]) ∈ t p := by
    exact (eventually_all_finset S).mpr fun p hp =>
      (primeLim S a b p hp).eventually (mem_interior_iff_mem_nhds.mp (ha p))
  obtain ⟨n,hn,hr⟩ := (good.and ((realLim S a b).eventually (mem_interior_iff_mem_nhds.mp hb))).exists
  refine ⟨_,?_,blend S a b n,rfl⟩
  exact sub ⟨st (fun p hp => hn p hp),hr⟩
