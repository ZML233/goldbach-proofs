import Conjectures.TriangleLogSaving.SI16V2.Primes

namespace Sixteen
open Real
noncomputable section

lemma nearby {P K : ℕ} {X u σ t : ℝ} (hp : 16 ≤ P) (hx : (P:ℝ) ≤ X)
    (hk : (K:ℝ) = 4*X) (hσ : |σ| ≤ 5*P) (ht : |t| ≤ log P) :
    |baseTwist X u + σ + t - u| ≤ 10*(K:ℝ) := by
  have hp' : (16:ℝ) ≤ P := by exact_mod_cast hp
  have hx' : 0 ≤ X := by linarith
  have ht' := ht.trans (log_le_sub_one_of_pos (by linarith))
  have hπ := mul_le_mul_of_nonneg_right pi_le_four hx'
  have hπ' := mul_nonneg pi_pos.le hx'
  unfold baseTwist
  rw [abs_le] at hσ ht' ⊢
  constructor <;> linarith

/- In fact the prime distance is uniformly bounded. Dependence on the
relative width is allowed in the threshold and in the smallness constant. -/
lemma Window.bound {w : ℝ → ℝ} {D : ℕ → ℝ} (hw : Window w) (hD : ∀ i, 0 < D i) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∃ c X₀ : ℝ, 0 < c ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → Sweep D X δ u H B →
      ∀ ⦃η⦄, 0 ≤ η → Mean w B u H η →
      ∀ ⦃a⦄, UnitCM a → 0 < energy (W w u H) (F K a) →
      Small w B X δ u H η K a c →
      ∃ τ : ℝ, |τ-u| ≤ 10*(K:ℝ) ∧ pd K a τ ≤ C := by
  obtain ⟨C,hC,M,hM,hi⟩ := fixed_inverse
  obtain ⟨R,hR,htail⟩ := prime_tail
  obtain ⟨ε,N,hε,_,hrec⟩ := recovery
  refine ⟨C+R,add_pos hC hR,?_⟩
  intro δ hd hd'
  obtain ⟨c,X₀,hc,h₀,hres⟩ := hw.rescale hD hd hd' hε (max M N)
  refine ⟨c,X₀,hc,h₀,?_⟩
  intro X u H B K hx hk hsw η hη hmean a ha hv hsmall
  obtain ⟨P,φ,hp,hpx,hkp,hs,he⟩ := hres hx hk hsw hη hmean ha hv hsmall
  obtain ⟨hm,hn⟩ := max_le_iff.mp hp
  have hp' := hM.trans hm
  have hpk : P ≤ K := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hpx,hk,hx,h₀])
  let s := baseTwist X u
  obtain ⟨σ,hσ,hbig⟩ := hrec P hn φ _ hs (ha.tw s) he
  obtain ⟨t,ht,hpd⟩ := hi P hm _ ((ha.tw s).tw σ) hbig
  have heq : twist (twist a s) σ = twist a (s+σ) := funext (twist_twice a s σ)
  rw [heq] at hpd
  unfold pd at hpd
  simp only [twist_twice] at hpd
  change pd P a (s+σ+t) ≤ C at hpd
  refine ⟨s+σ+t,nearby hp' hpx hk hσ ht,?_⟩
  exact (htail P K hp' hpk hkp a ha _).trans (add_le_add hpd (le_refl R))

end
end Sixteen
