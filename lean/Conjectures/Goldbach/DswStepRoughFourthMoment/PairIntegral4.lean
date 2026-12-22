import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFibers4
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakMomentLink

section
-- PairIntegral4
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open DSWWeak

theorem common_pair (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (G U V θ t s : K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    Mi.E ψ (G*U) (θ*t)*conj (Mi.E ψ (G*V) (θ*s)) =
    Mi.E ψ (G*U*V) (θ*(t*V-s*U)) := by
  rw [←E_neg ψ ha hn, ←Mi.liftE ψ V (G*U) (θ*t) hV (hG.mul hU),
    ←Mi.liftE ψ U (G*V) (-(θ*s)) hU (hG.mul hV),
    show V*(G*U)=G*U*V by ring, show U*(G*V)=G*U*V by ring, ←Mi.eadd ψ ha]
  congr 1;ring

theorem pair_congr (G U V t s c:K[X]) (h1:IsCoprime (G*U) c) (h2:IsCoprime (G*V) c) :
    c∣(G*U*V)*(t*invC (G*U) c - s*invC (G*V) c)-(t*V-s*U) := by
  obtain ⟨k,hk⟩:=invC_ok h1
  obtain ⟨l,hl⟩:=invC_ok h2
  exact ⟨t*V*k-s*U*l,by linear_combination t*V*hk-s*U*hl⟩

theorem pair_phase (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (G U V θ t s u c w:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    rowphase ψ θ u c w (G*U,t) * conj (rowphase ψ θ u c w (G*V,s)) =
    if IsCoprime c (G*U*V) then
        Mi.E ψ (G*U*V) (u*(θ*(t*V-s*U))) *
        Mi.E ψ c (w*(t*invC (G*U) c - s*invC (G*V) c)) else 0 := by
  have hiff : IsCoprime c (G*U*V) ↔ IsCoprime (G*U) c ∧ IsCoprime (G*V) c := by
    constructor
    · intro h; exact ⟨h.symm.of_isCoprime_of_dvd_left (dvd_mul_right _ _),
        h.symm.of_isCoprime_of_dvd_left ⟨U,by ring⟩⟩
    · rintro ⟨h1,h2⟩; exact (h1.mul_left (IsCoprime.mul_left_iff.mp h2).2).symm
  unfold rowphase
  change (if IsCoprime (G*U) c then _ else 0) * conj (if IsCoprime (G*V) c then _ else 0)=_
  by_cases h1:IsCoprime (G*U) c
  · by_cases h2:IsCoprime (G*V) c
    · rw [if_pos h1,if_pos h2,if_pos (hiff.mpr ⟨h1,h2⟩),map_mul,mul_mul_mul_comm,
          common_pair ψ ha hn G U V (θ*u) t s hG hU hV,←E_neg ψ ha hn,←Mi.eadd ψ ha]
      congr 2 <;> ring
    · simp [h2,not_congr hiff |>.mpr (by tauto : ¬(IsCoprime (G*U) c∧IsCoprime (G*V) c))]
  · simp [h1,not_congr hiff |>.mpr (by tauto : ¬(IsCoprime (G*U) c∧IsCoprime (G*V) c))]

def pairIntegral (ψ:K→ℂ) (A B t s θ:K[X]) (r j:ℕ) :=
    ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))




theorem pair_integral (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (G U V θ t s:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (r j:ℕ) :
    pairIntegral ψ (G*U) (G*V) t s θ r j =
    (if window (G*U*V) (θ*(t*V-s*U)) j then (Fintype.card K:ℂ)^j*cfreq ψ r (G*U*V) (t*V-s*U) else 0) := by
  let D := G*U*V
  let Z := t*V-s*U
  have hD : D.Monic := (hG.mul hU).mul hV
  have one (u:K[X]) :
    (∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     rowphase ψ θ u c w (G*U,t)*conj (rowphase ψ θ u c w (G*V,s))) =
    Mi.E ψ D (u*(θ*Z)) * cfreq ψ r D Z := by
    rw [cfreq,mul_sum,sum_filter]
    apply sum_congr rfl;intro c hc
    by_cases g:IsCoprime c D
    · rw [if_pos g]
      simp_rw [pair_phase ψ ha hn G U V θ t s u c _ hG hU hV,
        if_pos (show IsCoprime c (G*U*V) from g)]
      rw [←mul_sum]
      congr 1
      have h1 : IsCoprime (G*U) c := g.symm.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
      have h2 : IsCoprime (G*V) c := g.symm.of_isCoprime_of_dvd_left ⟨U,by dsimp [D]; ring⟩
      have he := residue_numerator ψ c D _ Z (Mi.miff.mp hc).1.ne_zero g.symm (pair_congr G U V t s c h1 h2)
      simpa only [(Mi.miff.mp hc).2] using he
    · simp only [pair_phase ψ ha hn G U V θ t s u c _ hG hU hV, if_neg g,if_neg (show ¬IsCoprime c (G*U*V) from g), sum_const_zero]
  unfold pairIntegral
  simp_rw [one]
  rw [←sum_mul,avg_window ψ ha hn hne D (θ*Z) hD j]
  split <;> simp [D,Z, *]
end Score4DSW
end
end
