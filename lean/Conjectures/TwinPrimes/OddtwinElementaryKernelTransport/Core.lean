import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Chain
import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Flat
import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Tri

namespace ElementaryKernelTransport

private lemma center_limit {F : Type} [Field F] [Fintype F] (G : Good F)
    (c : ℝ) (hc : 0 < c) : Vanish (F:=F) (remainder c) := by
  obtain ⟨ha, hs, hu, hl, _⟩ := G
  obtain ⟨hL,hBL⟩ := hs c hc
  obtain ⟨hH,hIH⟩ := hu c hc
  exact chain F c (ha c hc) hL hBL hH hIH (hl c hc)

private lemma difference_bound {x y z t ε : ℝ}
    (hx : |x| ≤ ε/2) (hy : |y| ≤ ε/2) (hz : |z| ≤ ε/2)
    (he : x - 2*y + z = 2*t) : |t| ≤ ε := by
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith only [hx, hy, hz, he]

-- 对同一筛比和次数取三个中心值，二阶差分恰好给出常权项的两倍。
lemma flat_limit {F : Type} [Field F] [Fintype F] (G : Good F) :
    Vanish (F:=F) (fun κ n s h => D κ n s h (flat n) (flat n)) := by
  intro ε hε
  obtain ⟨a, ha, A₁⟩ := center_limit G 1 one_pos _ (half_pos hε)
  obtain ⟨b, hb, A₂⟩ := center_limit G 2 (by norm_num) _ (half_pos hε)
  obtain ⟨c, hc, A₃⟩ := center_limit G 3 (by norm_num) _ (half_pos hε)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), fun κ hκ hle => ?_⟩
  obtain ⟨h₁, h₂₃⟩ := le_min_iff.mp hle
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h₂₃
  filter_upwards [A₁ κ hκ h₁, A₂ κ hκ h₂, A₃ κ hκ h₃] with n h₁ h₂ h₃ s h hs
  exact difference_bound (h₁ s h hs) (h₂ s h hs) (h₃ s h hs) (difference κ n s h)

private lemma transport_bound {x y z t u k ε : ℝ}
    (hxy : |x - y| ≤ ε/3) (ht : |t| ≤ ε/3/(|k| + 1)) (hu : |u| ≤ ε/3)
    (hyz : y - z = k*t + u) : |x - z| ≤ ε := by
  have hk : |k*t| ≤ ε/3 := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg t)).trans ((le_div_iff₀ (by positivity : 0 < |k| + 1)).mp ht)
  rw [abs_le] at hxy hk hu ⊢
  constructor <;> linarith only [hxy, hk, hu, hyz]

theorem transport (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (G : Good F)
    (c k : ℝ) (step : ℕ → ℝ) (hc : 0 < c)
    (hstep : ∀ i, 8*(i+1) ≥ 3*7200 → step i = 0) :
    Vanish (F:=F) (fun κ n s h => d c I I κ n s h - S c k step grid κ n s h) := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hek : 0 < ε/3/(|k| + 1) := by positivity
  obtain ⟨a, ha, hmain⟩ := G.2.2.2.1 c hc _ he
  obtain ⟨b, hb, hflat⟩ := flat_limit G _ hek
  obtain ⟨v, hv, hadj⟩ := G.2.2.2.2 step hstep _ he
  refine ⟨min a (min b v), lt_min ha (lt_min hb hv), fun κ hκ hle => ?_⟩
  obtain ⟨h₁, h₂₃⟩ := le_min_iff.mp hle
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h₂₃
  filter_upwards [hmain κ hκ h₁, hflat κ hκ h₂, hadj κ hκ h₃] with n hm hf hu s h hs
  exact transport_bound (hm s h hs) (hf s h hs) (hu s h hs)
    (triangular F h2 c k step κ n s h)

end ElementaryKernelTransport
