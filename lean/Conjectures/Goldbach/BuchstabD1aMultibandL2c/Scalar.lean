import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Curve

section

/- The seed and distribution errors are sent to zero only after
   the marked and sifting densities have been passed to their limits. -/
noncomputable section
namespace L2cCurve
open Filter
open scoped Topology

def basic (u : Bool) (f k : ℝ) :=
  if u then (f+k)*Real.exp k else f - Real.exp k*k

def loss (w k : ℝ) := (Real.exp k - 1 + k*Real.exp k)*(w+k)

def model (u : Bool) (V f D w k P R C : ℝ) :=
  if u then V*P*R*basic u f k/D + k
  else V*P*R*basic u f k/D - V*P*C*loss w k - 3*k

variable {u : Bool} {V P R C f D w N S Q U L X k B : ℝ}

theorem along_trans {x y z : ℝ} (h : Along u x y) (h' : Along u y z) : Along u x z := by
  cases u
  · exact le_trans (show z ≤ y from h') h
  exact le_trans (show x ≤ y from h) h'

theorem lower_product {l a x y b z : ℝ} (hl : l ≤ a) (ha : a ≤ x) (hx : 0 ≤ a)
    (hb : b ≤ y) (hz : y ≤ z) (hy : 0 ≤ y) :
    x*b - (x*z - l*z) ≤ a*y := by
  have h₁ := mul_le_mul_of_nonneg_left hb (hx.trans ha)
  have h₂ := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (hl.trans ha))
  have h₃ := mul_le_mul_of_nonneg_right hl hy
  linarith only [h₁,h₂,h₃]

theorem basic_bound (hd : 0 < D) (hs : 0 ≤ S) (hq : 0 ≤ Q) (hf : 0 ≤ f)
    (hk : 0 < k) (hu : U ≤ S * Real.exp k) (hsu : S ≤ U)
    (h : Along u (D*X) (changed u f k * Q)) :
    Along u (U*X) (S*Q*basic u f k/D) := by
  cases u
  · change (f-k)*Q ≤ D*X at h
    change S*Q*(f-Real.exp k*k)/D ≤ U*X
    rw [div_le_iff₀ hd]
    have h₁ := mul_le_mul_of_nonneg_left h (hs.trans hsu)
    have h₂ := mul_le_mul_of_nonneg_right hsu (mul_nonneg hf hq)
    have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg hk.le hq)
    linarith only [h₁,h₂,h₃]
  change D*X ≤ (f+k)*Q at h
  change U*X ≤ S*Q*((f+k)*Real.exp k)/D
  rw [le_div_iff₀ hd]
  have h₁ := mul_le_mul_of_nonneg_left h (hs.trans hsu)
  have h₂ := mul_le_mul_of_nonneg_right hu (mul_nonneg (add_nonneg hf hk.le) hq)
  linarith only [h₁,h₂]

theorem scale_basic (hv : 0 ≤ V) (hn : 0 ≤ N) (hp : 0 ≤ P)
    (hr : R*B = N*(S*Q)) (h : Along u (U*X) (S*Q*basic u f k/D)) :
    Along u (V*N*P*U*X) (V*P*R*basic u f k/D*B) := by
  have h₁ : V*N*P*U*X = V*N*P*(U*X) := by ring
  have h₂ : V*P*R*basic u f k/D*B = V*N*P*(S*Q*basic u f k/D) := by
    calc
      _ = V*P*(R*B)*basic u f k/D := by ring
      _ = _ := by rw [hr]; ring
  rw [h₁,h₂]
  have h₃ : 0 ≤ V*N*P := by positivity
  cases u
  · exact mul_le_mul_of_nonneg_left (show S*Q*basic false f k/D ≤ U*X from h) h₃
  exact mul_le_mul_of_nonneg_left (show U*X ≤ S*Q*basic true f k/D from h) h₃

theorem scale_loss (hv : 0 ≤ V) (hn : 0 ≤ N) (hp : 0 ≤ P)
    (hq : 0 ≤ Q) (hw : 0 < w) (hk : 0 < k)
    (hl : S * (1-k*Real.exp k) ≤ L) (hu : U ≤ S * Real.exp k) (hlu : L ≤ U)
    (hr : C*B = N*(S*Q)) (ht : X ≤ Q*(w+k)) :
    V*N*P*U*X - V*N*P*L*X ≤ V*P*C*loss w k*B := by
  have h₁ : U-L ≤ S * (Real.exp k - 1 + k*Real.exp k) := by linarith only [hl,hu]
  have h₂ := mul_le_mul ht h₁ (sub_nonneg.mpr hlu) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ V*N*P by positivity)
  calc
    _ = V*N*P * (X * (U-L)) := by ring
    _ ≤ _ := h₃
    _ = V*P*(N*(S*Q))*loss w k := by unfold loss; ring
    _ = _ := by rw [← hr]; ring

theorem model_upper {x a b : ℝ} (hb : 0 < B) (h : x ≤ a)
    (he : |a-b| ≤ k*B) (ht : b ≤ V*P*R*basic true f k/D*B) :
    x/B ≤ model true V f D w k P R C := by
  rw [div_le_iff₀ hb,model,ite_eq_left rfl]
  linarith only [h,(abs_le.mp he).2,ht]

theorem model_lower {x a b c d s t : ℝ} (hb : 0 < B) (h : a-(c-s) ≤ x)
    (he : |a-b| ≤ k*B) (he₁ : |c-d| ≤ k*B) (he₂ : |s-t| ≤ k*B)
    (ht : V*P*R*basic false f k/D*B ≤ b) (hl : d-t ≤ V*P*C*loss w k*B) :
    model false V f D w k P R C ≤ x/B := by
  rw [le_div_iff₀ hb,model,ite_eq_right (by decide : ¬ false = true)]
  linarith only [h,(abs_le.mp he).1,(abs_le.mp he₁).2,(abs_le.mp he₂).1,ht,hl]

private theorem base_model (u : Bool) (V f w D₀ p₀ : ℝ) (hd : 0 < D) :
    model u V f D w 0 p₀ D D₀ = V*p₀*f := by
  cases u <;> simp [model,basic,loss] <;> field_simp

private theorem left_model (u : Bool) (V f w D D₀ p₀ : ℝ) :
    Continuous (fun k : ℝ => model u V f D w k p₀ D D₀) := by
  cases u <;> simp only [model,basic,loss,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

private theorem choose_scalar {v e : ℝ} {a : ℝ → ℝ} (ha : Continuous a)
    (hz : a 0 = v) (he : 0 < e) :
    ∃ k : ℝ, 0 < k ∧ v-e < a k ∧ a k < v+e := by
  have ht : Tendsto a (𝓝[>] 0) (𝓝 v) := by
    rw [← hz]
    exact (ha.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  have hl : ∀ᶠ k : ℝ in 𝓝[>] 0, v-e < a k := ht.eventually (lt_mem_nhds (sub_lt_self v he))
  have hu : ∀ᶠ k : ℝ in 𝓝[>] 0, a k < v+e := ht.eventually (gt_mem_nhds (lt_add_of_pos_right v he))
  exact (hpos.and (hl.and hu)).exists

private theorem model_lim {p₀ D₀ : ℝ} {a r c : ℕ → ℝ}
    (u : Bool) (V f w D k : ℝ) (hp : Tendsto a atTop (𝓝 p₀))
    (hr : Tendsto r atTop (𝓝 D)) (hc : Tendsto c atTop (𝓝 D₀)) :
    Tendsto (fun n => model u V f D w k (a n) (r n) (c n)) atTop
      (𝓝 (model u V f D w k p₀ D D₀)) := by
  have hv := hp.const_mul V
  have hb := (((hv.mul hr).mul_const (basic u f k)).div_const D)
  have hl := ((hv.mul hc).mul_const (loss w k))
  cases u
  · exact (hb.sub hl).sub_const (3*k)
  exact hb.add_const k

theorem choose_model {p₀ D₀ e : ℝ} {a r c : ℕ → ℝ}
    (u : Bool) (V f w : ℝ) (hd : 0 < D) (hp : Tendsto a atTop (𝓝 p₀))
    (hr : Tendsto r atTop (𝓝 D)) (hc : Tendsto c atTop (𝓝 D₀)) (he : 0 < e) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      Along u (model u V f D w k (a n) (r n) (c n)) (changed u (V*p₀*f) e) := by
  obtain ⟨k,hk,hlo,hhi⟩ := choose_scalar (left_model u V f w D D₀ p₀)
    (base_model u V f w D₀ p₀ hd) he
  have hn := model_lim u V f w D k hp hr hc
  refine ⟨k,hk,?_⟩
  filter_upwards [hn.eventually_const_le hlo,hn.eventually_le_const hhi] with n hl hu
  cases u
  · exact hl
  exact hu

end L2cCurve
end

end
