import Conjectures.Oeis.A240088.Cone

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

structure V where
  x : ℤ
  b : ℤ
  y : ℤ

structure M where
  a : V
  b : V
  c : V

def V.dot (r z : V) : ℤ := r.x * z.x + r.b * z.b + r.y * z.y

def V.scale (d : ℤ) (z : V) : V := ⟨d * z.x, d * z.b, d * z.y⟩

def V.row (r : V) (m : M) : V :=
  ⟨r.dot ⟨m.a.x, m.b.x, m.c.x⟩, r.dot ⟨m.a.b, m.b.b, m.c.b⟩, r.dot ⟨m.a.y, m.b.y, m.c.y⟩⟩

def M.act (m : M) (z : V) : V := ⟨m.a.dot z, m.b.dot z, m.c.dot z⟩

lemma V.dot_row (r z : V) (m : M) : (r.row m).dot z = r.dot (m.act z) := by
  simp only [row, dot, M.act]
  ring

lemma V.dot_scale (r z : V) (d : ℤ) : r.dot (scale d z) = d * r.dot z := by
  simp only [scale, dot]
  ring

def Point (n : ℕ) (z : V) : Prop := Sol n z.x z.b z.y

end Polygonal345.Plane

namespace Polygonal345.Plane

def innerQ (s t : V) : ℤ := s.x * t.x + 3 * s.b * t.b + 6 * s.y * t.y

def M.X (m : M) : V := ⟨m.a.x,m.b.x,m.c.x⟩
def M.B (m : M) : V := ⟨m.a.b,m.b.b,m.c.b⟩
def M.Y (m : M) : V := ⟨m.a.y,m.b.y,m.c.y⟩

def Gram (p : ℤ) (m : M) : Prop :=
  innerQ m.X m.X = p * p ∧ innerQ m.B m.B = 3 * p * p ∧ innerQ m.Y m.Y = 6 * p * p ∧
  innerQ m.X m.B = 0 ∧ innerQ m.X m.Y = 0 ∧ innerQ m.B m.Y = 0 ∧
  (m.a.x - p) % 3 = 0 ∧ m.a.b % 3 = 0 ∧ m.a.y % 3 = 0

instance (p : ℤ) (m : M) : Decidable (Gram p m) := by unfold Gram; infer_instance

variable {n : ℕ} {u : Bool} {z w r : V} {m : M} {p d : ℤ}

set_option maxHeartbeats 1000000 in
theorem Gram.norm (hg : Gram p m) (v : V) :
    Q (m.a.dot v) (m.b.dot v) (m.c.dot v) = p ^ 2 * Q v.x v.b v.y := by
  rcases hg with ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩
  simp only [innerQ, M.X, M.B, M.Y, V.dot, Q] at *
  linear_combination v.x ^ 2 * h₁ + v.b ^ 2 * h₂ + v.y ^ 2 * h₃ +
    2 * v.x * v.b * h₄ + 2 * v.x * v.y * h₅ + 2 * v.b * v.y * h₆

lemma primeToThree (hp : p % 3 ≠ 0) : IsCoprime (3 : ℤ) p := by
  rcases show p % 3 = 1 ∨ p % 3 = 2 by omega with h|h
  · exact ⟨-(p / 3),1,by omega⟩
  · exact ⟨p / 3 + 1,-1,by omega⟩

theorem Gram.pos (hg : Gram p m) (hp : 0 < p) (hc : p % 3 ≠ 0)
    (hw : Point n w) (hn : ¬ Rep n)
    (ha : p ∣ m.a.dot w) (hb : p ∣ m.b.dot w) (hy : p ∣ m.c.dot w) :
    0 < m.a.dot w + 3 * m.b.dot w := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨y, ey⟩ := hy
  have hu := hg.norm w
  rw [ea, eb, ey, hw.1] at hu
  have hq : Q a b y = 6 * (n : ℤ) + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    rw [← hu]
    unfold Q
    ring
  have he : a % 3 = 1 := by
    obtain ⟨_,_,_,_,_,_,hx,hb,hy⟩ := hg
    have h₀ := hw.2
    have h₁ : (3 : ℤ) ∣ p * (a - 1) := by
      rw [show p * (a - 1) = (m.a.x - p) * w.x + m.a.b * w.b + m.a.y * w.y +
        p * (w.x - 1) by unfold V.dot at ea; linear_combination -ea]
      apply dvd_add
      · exact dvd_add (dvd_add (dvd_mul_of_dvd_left (by omega) _)
          (dvd_mul_of_dvd_left (by omega) _)) (dvd_mul_of_dvd_left (by omega) _)
      · exact dvd_mul_of_dvd_right (by omega) _
    have := (primeToThree hc).dvd_of_dvd_mul_left h₁
    omega
  have := (Sol.bounds ⟨hq, he⟩ hn).2.1
  rw [ea, eb, show p * a + 3 * (p * b) = p * (a + 3 * b) by ring]
  exact mul_pos hp (by omega)

def Multiple (p : ℤ) (t r : V) (k : ℤ) : Prop :=
  (t.x - k * r.x) % p = 0 ∧ (t.b - k * r.b) % p = 0 ∧ (t.y - k * r.y) % p = 0

instance (p : ℤ) (t r : V) (k : ℤ) : Decidable (Multiple p t r k) :=
  by unfold Multiple; infer_instance

lemma Multiple.div {t : V} {k : ℤ} (h : Multiple p t r k) (hr : p ∣ r.dot z) :
    p ∣ t.dot z := by
  obtain ⟨a,b,c⟩ := h
  rw [show t.dot z = (t.x - k * r.x) * z.x + (t.b - k * r.b) * z.b +
    (t.y - k * r.y) * z.y + k * r.dot z by unfold V.dot; ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero a) _)
    (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero b) _))
    (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero c) _)) (dvd_mul_of_dvd_right hr _)

def M.bound (m : M) : V := ⟨m.a.x + 3 * m.b.x, m.a.b + 3 * m.b.b, m.a.y + 3 * m.b.y⟩

end Polygonal345.Plane

namespace Polygonal345.Plane

/- A family of planes A t² + B t + C over the residue field.
For z on the ternary quadric the discriminant is −2 d² Q(z). -/
structure Chart where
  A : V
  B : V
  C : V
  d : ℤ

def Chart.row (c : Chart) (t : ℤ) : V :=
  ⟨c.A.x * t ^ 2 + c.B.x * t + c.C.x, c.A.b * t ^ 2 + c.B.b * t + c.C.b,
    c.A.y * t ^ 2 + c.B.y * t + c.C.y⟩

def Chart.disc (c : Chart) (z : V) : ℤ :=
  c.B.dot z ^ 2 - 4 * c.A.dot z * c.C.dot z + 2 * c.d ^ 2 * Q z.x z.b z.y

def Shape (p : ℤ) (c : Chart) : Prop :=
  c.d % p ≠ 0 ∧ c.disc ⟨1,0,0⟩ % p = 0 ∧ c.disc ⟨0,1,0⟩ % p = 0 ∧
  c.disc ⟨0,0,1⟩ % p = 0 ∧ c.disc ⟨1,1,0⟩ % p = 0 ∧
  c.disc ⟨1,0,1⟩ % p = 0 ∧ c.disc ⟨0,1,1⟩ % p = 0

instance (p : ℤ) (c : Chart) : Decidable (Shape p c) := by unfold Shape; infer_instance

variable {c : Chart} {p n : ℕ} {z : V} {u full : Bool}

set_option maxHeartbeats 1400000 in
lemma Shape.vanish (h : Shape p c) (z : V) : (p : ℤ) ∣ c.disc z := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  rw [show c.disc z =
    c.disc ⟨1,0,0⟩ * (z.x ^ 2 - z.x * z.b - z.x * z.y) +
    c.disc ⟨0,1,0⟩ * (z.b ^ 2 - z.x * z.b - z.b * z.y) +
    c.disc ⟨0,0,1⟩ * (z.y ^ 2 - z.x * z.y - z.b * z.y) +
    c.disc ⟨1,1,0⟩ * (z.x * z.b) + c.disc ⟨1,0,1⟩ * (z.x * z.y) +
    c.disc ⟨0,1,1⟩ * (z.b * z.y) by simp only [Chart.disc, V.dot, Q]; ring]
  repeat' apply dvd_add
  all_goals apply dvd_mul_of_dvd_left; apply Int.dvd_of_emod_eq_zero; assumption

lemma discrim [Fact p.Prime] (hp : 3 < p)
    (A B C D S : ZMod p) (hd : D ≠ 0) (e : B ^ 2 - 4 * A * C = D ^ 2 * S)
    (h : ∀ t : ZMod p, A * t ^ 2 + B * t + C ≠ 0)
    (ha : full = true → A ≠ 0) (hs : IsSquare S) :
    full = false ∧ S = 0 := by
  by_cases h₀ : A = 0
  · have hf : full = false := by cases full <;> first | rfl | exact (ha rfl h₀).elim
    have hb : B = 0 := by
      by_contra hb
      apply h (-C / B)
      rw [h₀, zero_mul, zero_add, mul_div_cancel₀ _ hb, neg_add_cancel]
    rw [h₀, hb] at e
    simp only [ne_eq, hd, not_false_eq_true, OfNat.ofNat_ne_zero, zero_pow, mul_zero,
      zero_mul, sub_zero, eq_comm (a := (0 : ZMod p)), mul_eq_zero, pow_eq_zero_iff, false_or] at e
    exact ⟨hf, e⟩
  obtain ⟨s,hs⟩ := hs.exists_sq S
  rw [hs] at e
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have ht : (2 : ℤ) % p ≠ 0 := by
      rw [Int.emod_eq_of_lt (by decide) (by omega)]
      decide
    simpa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] using
      (show ((2 : ℤ) : ZMod p) ≠ 0 by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
        exact ht)
  apply False.elim
  apply h ((D * s - B) / (2 * A))
  field_simp
  linear_combination -e

def Excluded (p : ℕ) (full : Bool) (n : ℕ) : Prop :=
  IsSquare (-2 * (6 * (n : ZMod p) + 1)) → full = false ∧ -2 * (6 * (n : ZMod p) + 1) = 0

end Polygonal345.Plane

namespace Polygonal345.Plane

inductive Sector where
  | up | both | back

def Sector.vertices : Sector → List V
  | .up   => [⟨10,2,3⟩,⟨18,2,5⟩,⟨43,7,10⟩]
  | .both => [⟨43,7,10⟩,⟨18,2,5⟩,⟨4,0,1⟩,⟨33,5,7⟩]
  | .back => [⟨43,7,10⟩,⟨33,5,7⟩,⟨5,1,1⟩]

def cuts (s : Sector) (r : V) : Bool := s.vertices.all (fun v => decide (r.dot v ≤ 0))

structure Domain (n : ℕ) (s : Sector) (z : V) : Prop where
  pt : Point n z
  nonpos : ∀ {r : V}, cuts s r = true → r.dot z ≤ 0

lemma domain_exists (n : ℕ) (hn : ¬ Rep n) : ∃ z : V, ∃ s : Sector, Domain n s z := by
  obtain ⟨x,b,y,h,hl⟩ := longer n hn
  have := h.lower
  have := h.upper
  refine ⟨⟨x,b,y⟩,?_⟩
  by_cases hz : 3 * x ≤ 7 * b + 8 * y
  · refine ⟨.up, h.sol, ?_⟩
    intro r h₀
    simp only [cuts, Sector.vertices, List.all_cons, List.all_nil, Bool.and_eq_true,
      decide_eq_true_eq, and_true] at h₀
    have e₁ := mul_nonpos_of_nonpos_of_nonneg h₀.1 (show 0 ≤ -3*x+7*b+8*y by omega)
    have e₂ := mul_nonpos_of_nonpos_of_nonneg h₀.2.1 (show 0 ≤ x-29*b+16*y by omega)
    have e₃ := mul_nonpos_of_nonpos_of_nonneg h₀.2.2 (show 0 ≤ x+b-4*y by omega)
    simp only [V.dot] at e₁ e₂ e₃ ⊢
    linarith only [e₁,e₂,e₃]
  by_cases hu : x + 16 * y ≤ 29 * b
  · refine ⟨.back,h.sol,?_⟩
    intro r h₀
    simp only [cuts, Sector.vertices, List.all_cons, List.all_nil, Bool.and_eq_true,
      decide_eq_true_eq, and_true] at h₀
    have e₁ := mul_nonpos_of_nonpos_of_nonneg h₀.1 (show 0 ≤ -x+b+4*y by omega)
    have e₂ := mul_nonpos_of_nonpos_of_nonneg h₀.2.1 (show 0 ≤ 3*x-7*b-8*y by omega)
    have e₃ := mul_nonpos_of_nonpos_of_nonneg h₀.2.2 (show 0 ≤ -x+29*b-16*y by omega)
    simp only [V.dot] at e₁ e₂ e₃ ⊢
    linarith only [e₁,e₂,e₃]
  refine ⟨.both,h.sol,?_⟩
  intro r h₀
  simp only [cuts, Sector.vertices, List.all_cons, List.all_nil, Bool.and_eq_true,
    decide_eq_true_eq, and_true] at h₀
  by_cases h' : 7*x ≤ 3*b+28*y
  · have e₁ := mul_nonpos_of_nonpos_of_nonneg h₀.1 (show 0 ≤ x+b-4*y by omega)
    have e₂ := mul_nonpos_of_nonpos_of_nonneg h₀.2.1 (show 0 ≤ -7*x+3*b+28*y by omega)
    have e₃ := mul_nonpos_of_nonpos_of_nonneg h₀.2.2.1 (show 0 ≤ 3*x-7*b-8*y by omega)
    simp only [V.dot] at e₁ e₂ e₃ ⊢
    linarith only [e₁,e₂,e₃]
  · have e₁ := mul_nonpos_of_nonpos_of_nonneg h₀.1 (show 0 ≤ -x+b+4*y by omega)
    have e₂ := mul_nonpos_of_nonpos_of_nonneg h₀.2.2.1 (show 0 ≤ x-29*b+16*y by omega)
    have e₃ := mul_nonpos_of_nonpos_of_nonneg h₀.2.2.2 (show 0 ≤ 7*x-3*b-28*y by omega)
    simp only [V.dot] at e₁ e₂ e₃ ⊢
    linarith only [e₁,e₂,e₃]

inductive Turn where
  | Z | F | U

def Turn.mat : Turn → M
  | .Z => ⟨⟨3,0,0⟩,⟨0,1,4⟩,⟨0,-2,1⟩⟩
  | .F => ⟨⟨3,0,0⟩,⟨0,-1,-4⟩,⟨0,2,-1⟩⟩
  | .U => ⟨⟨0,-3,6⟩,⟨1,-2,-2⟩,⟨1,1,1⟩⟩

def Turn.side : Turn → V
  | .Z | .F => ⟨-1,1,4⟩
  | .U => ⟨1,-1,-4⟩

def M.prod (a b : M) : M := ⟨a.a.row b,a.b.row b,a.c.row b⟩

def Lift (n : ℕ) (z : V) (d : ℤ) (m : M) : Prop :=
  ∃ w : V, Point n w ∧ m.act z = V.scale d w

variable {n : ℕ} {s : Sector} {z : V} {d : ℤ} {m : M}

theorem oneTurn (v : V) (t : Turn) (hn : ¬ Rep n) (h : Point n v)
    (hy : 0 ≤ v.y) (ht : t.side.dot v ≤ 0) : Lift n v 3 t.mat := by
  unfold Point at h
  have hy' : 0 < v.y := by
    by_contra! he
    have ee := h.1
    rw [show v.y = 0 by omega] at ee
    exact hn (rep_binary n ⟨v.x,v.b,by simpa [Q] using ee⟩)
  have hr := h.forward hn hy'
  cases t <;> simp only [Turn.side, V.dot] at ht
  · rcases hr with hr | hr
    · have h₁ := h.byThree hr.1
      refine ⟨⟨v.x,(v.b+v.y)/3+v.y,(v.b+v.y)/3-v.b⟩, h₁, ?_⟩
      simp only [M.act, Turn.mat, V.scale, V.dot, V.mk.injEq]
      omega
    · omega
  · rcases hr with hr | hr
    · have h₁ := (h.byThree hr.1).negB.negY
      refine ⟨⟨v.x,-((v.b+v.y)/3+v.y),-((v.b+v.y)/3-v.b)⟩, h₁, ?_⟩
      simp only [M.act, Turn.mat, V.scale, V.dot, V.mk.injEq]
      omega
    · omega
  · rcases hr with hr | hr
    · omega
    · have h₁ := h.rot hr.1
      let i := (v.x + v.b + v.y) / 3
      refine ⟨⟨2*v.y-v.b,v.x-2*i,i⟩, h₁, ?_⟩
      simp only [M.act, Turn.mat, V.scale, V.dot, V.mk.injEq, i]
      omega

theorem Lift.turn (t : Turn) (hn : ¬ Rep n) (h : Domain n s z) (hd : 0 < d)
    (hm : Lift n z d m) (hy : cuts s (V.row ⟨0,0,-1⟩ m) = true)
    (ht : cuts s (t.side.row m) = true) : Lift n z (3*d) (t.mat.prod m) := by
  obtain ⟨v,hv,he⟩ := hm
  have aux {r : V} (h₀ : cuts s (r.row m) = true) : r.dot v ≤ 0 := by
    have hh := h.nonpos h₀
    rw [V.dot_row, he, V.dot_scale] at hh
    exact nonpos_of_mul_nonpos_right hh hd
  obtain ⟨w, hw, he'⟩ := oneTurn v t hn hv (by simpa [V.dot] using aux hy) (aux ht)
  refine ⟨w, hw, ?_⟩
  have e : (t.mat.prod m).act z = V.scale d (t.mat.act v) := by
    simp only [M.prod, M.act, V.dot_row]
    simp only [M.act] at he
    rw [he]
    simp only [V.dot_scale]
    rfl
  rw [e,he']
  simp only [V.scale, V.mk.injEq]
  constructor
  · ring
  constructor <;> ring

end Polygonal345.Plane
