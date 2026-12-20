import Conjectures.TriangleLogSaving.SI16V2.Cutoff

namespace Sixteen
open Real Finset
open scoped ComplexConjugate
noncomputable section

def twist (a : ℕ → ℂ) (s : ℝ) (k : ℕ) := a k * E (-s*log k)

variable {X δ u H r t : ℝ} {D : ℕ → ℝ} {B : ℝ → ℝ} {a : ℕ → ℂ} {m P k : ℕ}

lemma UnitCM.tw (ha : UnitCM a) (s : ℝ) : UnitCM (twist a s) := by
  constructor
  · intro n hn
    rw [twist,norm_mul,en,ha.unit n hn,mul_one]
  · intro n m hn hm
    unfold twist
    rw [ha.mul n m hn hm,Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add,ea]
    ring

lemma twist_twice (a : ℕ → ℂ) (s t : ℝ) (n : ℕ) :
    twist (twist a s) t n = twist a (s+t) n := by
  unfold twist
  rw [mul_assoc,← ea,neg_add,add_mul]

lemma e_arg {z : ℂ} (hz : ‖z‖ = 1) : E z.arg = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul,mul_comm] at h
  exact h

lemma e_turn (n : ℕ) : E (2*π*n) = 1 := by
  unfold E
  rw [show Complex.I * ((2*π*n:ℝ):ℂ) = (n:ℂ)*(2*π*Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I _

lemma es (x y : ℝ) : E (x-y)*E y = E x := by rw [← ea, sub_add_cancel]

def origin (X δ u H : ℝ) (B : ℝ → ℝ) := leftPhase X u H B (X+δ*X/2)

def adjust (X δ u H : ℝ) (B : ℝ → ℝ) (a : ℕ → ℂ) (m : ℕ) :=
  Complex.arg (E (origin X δ u H B) * conj (twist a (baseTwist X u) m))

def piece (X δ u H : ℝ) (B : ℝ → ℝ) (a : ℕ → ℂ) (m P : ℕ) (t : ℝ) :=
  leftPhase X u H B (location m P t) - origin X δ u H B + adjust X δ u H B a m

def pieceD (X u H : ℝ) (B : ℝ → ℝ) (m P : ℕ) (t : ℝ) :=
  velocity X u H B (location m P t)

lemma e_phase (X u H : ℝ) (B : ℝ → ℝ) (n : ℕ) :
    E (leftPhase X u H B n) = E (theta u H B n)*E (-baseTwist X u*log n) := by
  have h := es (theta u H B n) (2*π*n)
  rw [e_turn,mul_one] at h
  unfold leftPhase
  rw [sub_eq_add_neg _ (baseTwist X u * log n),ea,h,neg_mul]

lemma piece_at (X δ u H : ℝ) (B : ℝ → ℝ) (ha : UnitCM a)
    (hm : 1 ≤ m) (hp : 1 ≤ P) (hk : 1 ≤ k) :
    ‖twist a (baseTwist X u) k - E (piece X δ u H B a m P (coord P k))‖^2 =
      loss u H B a (m*k) := by
  let s := baseTwist X u
  let z := twist a s m
  have hz : ‖z‖ = 1 := (ha.tw s).unit _ hm
  have hz' : ‖E (origin X δ u H B)*conj z‖ = 1 := by
    rw [norm_mul,en,RCLike.norm_conj,hz,mul_one]
  have heq : E (piece X δ u H B a m P (coord P k)) =
      E (theta u H B (m*k:ℕ))*E (-s*log (m*k:ℕ))*conj z := by
    unfold piece adjust
    rw [at_sample hp hk,ea,e_arg hz',← mul_assoc,es,e_phase]
  rw [heq]
  have hc : conj z * z = 1 := by rw [Complex.conj_mul',hz]; simp
  have hv : twist a (baseTwist X u) k * z = twist a s (m*k) := by
    rw [(ha.tw s).mul m k hm hk,mul_comm]
  have hnorm (w : ℂ) : ‖w‖ = ‖w*z‖ := by rw [norm_mul,hz,mul_one]
  rw [hnorm,sub_mul,hv,mul_assoc (_ * E _) (conj z),hc,mul_one,twist,← sub_mul,norm_mul,en,mul_one]
  rfl

lemma Sweep.piece_jet (h : Sweep D X δ u H B)
    (hx : location m P t ∈ central X δ) (hr : 0 < r) (hlarge : 1 ≤ r*X)
    (hs : ∀ y ∈ J u H, |speed B y-1| ≤ r) (a : ℕ → ℂ) :
    Jet (piece X δ u H B a m P) (pieceD X u H B m P) t (32*r*X) := by
  have hp := h.xp.trans_le (h.crange hx).1
  have hd := location_deriv m P t
  refine ⟨?_,?_,?_,_,(h.vel_deriv hx).comp t hd,?_⟩
  · unfold piece
    apply (abs_add_le _ _).trans
    have hv : |adjust X δ u H B a m| ≤ π := Complex.abs_arg_le_pi _
    unfold origin
    linarith only [h.phase_bd hx hr hs,hv,pi_le_four,hlarge]
  · have hf := (((h.phase_deriv hx).comp t hd).sub_const
      (origin X δ u H B)).add_const (adjust X δ u H B a m)
    rw [div_mul_cancel₀ _ hp.ne'] at hf
    exact hf
  · unfold pieceD
    linarith only [h.vel_bd hx hr hs,hlarge]
  · rw [abs_mul,abs_of_pos hp]
    apply (mul_le_mul (h.vel_slope hx hs) (h.crange hx).2 hp.le (by positivity)).trans_eq
    ring

end
end Sixteen
