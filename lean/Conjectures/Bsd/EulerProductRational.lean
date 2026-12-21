import Mathlib

/- An elementary version of Manin's height argument.
   Work on the symmetric biquadratic correspondence of abscissas.
   Factoring out the known root produces the next one over the polynomial
   ring itself. An upper parallelogram inequality is enough. -/
namespace TraceBound
noncomputable section
open Polynomial
variable {F : Type} [Field F]

private def ht (u v : F[X]) : ℕ := max u.natDegree v.natDegree

private lemma reducePair {u v : F[X]} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ r s t : F[X], IsCoprime r s ∧ t ≠ 0 ∧ u = t * r ∧ v = t * s ∧
      ht r s + t.natDegree = ht u v := by
  classical
  by_cases hv : v = 0
  · have hu := h.resolve_right (not_not.mpr hv)
    exact ⟨1,0,u,isCoprime_one_left,hu,by simp,by simp [hv],by simp [ht,hv]⟩
  let d := GCDMonoid.gcd u v
  have hd : d ≠ 0 := gcd_ne_zero_of_right hv
  have eu : u = d * (u / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left u v)).symm
  have ev : v = d * (v / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right u v)).symm
  refine ⟨u/d,v/d,d,isCoprime_div_gcd_div_gcd hv,hd,eu,ev,?_⟩
  have eqv : v.natDegree = d.natDegree + (v/d).natDegree := by
    conv => lhs; rw [ev]
    exact natDegree_mul hd (right_ne_zero_of_mul (ev ▸ hv))
  by_cases hu : u = 0
  · subst u
    simp only [ht,EuclideanDomain.zero_div,natDegree_zero,Nat.zero_max]
    omega
  have equ : u.natDegree = d.natDegree + (u/d).natDegree := by
    conv => lhs; rw [eu]
    exact natDegree_mul hd (right_ne_zero_of_mul (eu ▸ hu))
  unfold ht
  omega

private lemma htMul {r s u v : F[X]} (hr : r ≠ 0 ∨ s ≠ 0) (hu : u ≠ 0 ∨ v ≠ 0)
    (D : ℕ) (ha : (s*v).natDegree ≤ D) (hb : (r*v+s*u).natDegree ≤ D)
    (hc : (r*u).natDegree ≤ D) : ht r s + ht u v ≤ D := by
  unfold ht
  by_cases hr0 : r = 0
  · have hs := hr.resolve_left (not_not.mpr hr0)
    simp only [hr0,zero_mul,zero_add,natDegree_zero,Nat.zero_max] at hb ⊢
    by_cases hu0 : u = 0
    · rw [natDegree_mul hs (hu.resolve_left (not_not.mpr hu0))] at ha
      rw [hu0,natDegree_zero,Nat.zero_max]
      exact ha
    rw [natDegree_mul hs hu0] at hb
    by_cases hv0 : v = 0
    · simpa [hv0] using hb
    rw [natDegree_mul hs hv0] at ha
    omega
  by_cases hu0 : u = 0
  · have hv := hu.resolve_left (not_not.mpr hu0)
    simp only [hu0,mul_zero,add_zero,natDegree_zero,Nat.zero_max] at hb ⊢
    rw [natDegree_mul hr0 hv] at hb
    by_cases hs0 : s = 0
    · simpa [hs0] using hb
    rw [natDegree_mul hs0 hv] at ha
    omega
  rw [natDegree_mul hr0 hu0] at hc
  by_cases hs0 : s = 0
  · simp only [hs0,zero_mul,add_zero,natDegree_zero,Nat.max_zero] at hb ⊢
    by_cases hv0 : v = 0
    · simpa [hv0] using hc
    rw [natDegree_mul hr0 hv0] at hb
    omega
  by_cases hv0 : v = 0
  · simp only [hv0,mul_zero,zero_add,natDegree_zero,Nat.max_zero] at hb ⊢
    rw [natDegree_mul hs0 hu0] at hb
    omega
  rw [natDegree_mul hs0 hv0] at ha
  have h3 := natDegree_mul hr0 hv0
  have h4 := natDegree_mul hs0 hu0
  by_cases hm : (r*v).natDegree < (s*u).natDegree
  · rw [natDegree_add_eq_right_of_natDegree_lt hm] at hb
    omega
  by_cases hn : (s*u).natDegree < (r*v).natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt hn] at hb
    omega
  omega

private lemma conjugateRoot {a b c r s : F[X]} {D : ℕ}
    (hab : a ≠ 0 ∨ b ≠ 0) (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D)
    (hc : c.natDegree ≤ D) (hrs : IsCoprime r s) (h : a*r^2+b*r*s+c*s^2 = 0) :
    ∃ x y : F[X], IsCoprime x y ∧ a*x^2+b*x*y+c*y^2 = 0 ∧ ht r s + ht x y ≤ D := by
  obtain ⟨α,β,e⟩ := hrs
  let v := a*β*(α*r+β*s) - (b*r+c*s)*α^2 + a*α*β*r
  let u := c*α*(α*r+β*s) - (b*s+a*r)*β^2 + c*α*β*s
  have eq := congrArg (fun t => t^2) e
  change (α*r+β*s)^2 = (1:F[X])^2 at eq
  have ea : a = s*v := by
    unfold v
    linear_combination α^2*h - a*eq
  have eb : b = -(r*v+s*u) := by
    unfold u v
    linear_combination 2*α*β*h - b*eq
  have ec : c = r*u := by
    unfold u
    linear_combination β^2*h - c*eq
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hn
    simp [ea,eb,hn.1,hn.2] at hab
  have hmul : ht r s + ht u v ≤ D := by
    rw [ea] at ha
    rw [eb,natDegree_neg] at hb
    rw [ec] at hc
    exact htMul (show IsCoprime r s from ⟨α,β,e⟩).ne_zero_or_ne_zero huv D ha hb hc
  obtain ⟨x,y,t,hxy,ht0,eu,ev,htg⟩ := reducePair huv
  refine ⟨x,y,hxy,?_,by omega⟩
  rw [ea,eb,ec,eu,ev]
  ring

private def cub (a b c : F) : F[X] := X^3 + C a*X^2 + C b*X + C c

private def mid (a b c : F) (x y : F[X]) :=
  -(2:F[X]) * ((X*x+C b*y)*(x+X*y) + 2*C a*X*x*y + 2*C c*y^2)

private def tail (a b c : F) (x y : F[X]) :=
  (X*x-C b*y)^2 - 4*C c*(x+(X+C a)*y)*y

private def edge (a b c : F) (x y r s : F[X]) : Prop :=
  (x-X*y)^2 * r^2 + mid a b c x y * r * s + tail a b c x y * s^2 = 0

private lemma turn {a b c : F} {x y r s : F[X]} (h : edge a b c x y r s) :
    edge a b c r s x y := by
  unfold edge mid tail at *
  linear_combination h

private lemma cub_deg (a b c : F) : (cub a b c).natDegree = 3 := by
  unfold cub
  compute_degree!

private lemma walk {a b c : F} (h2 : (2:F) ≠ 0) {x y r s : F[X]}
    (hxy : IsCoprime x y) (hrs : IsCoprime r s) (h : edge a b c x y r s) :
    ∃ u v : F[X], IsCoprime u v ∧ edge a b c u v x y ∧
      ht r s + ht u v ≤ 2 * ht x y + 2 := by
  have hq : (x-X*y)^2 ≠ 0 ∨ mid a b c x y ≠ 0 := by
    by_cases he : x = X*y
    · right
      have hy : y ≠ 0 := by
        intro hy0
        have hh := hxy.ne_zero_or_ne_zero
        simp [he,hy0] at hh
      have eq : mid a b c x y = -(2:F[X])^2 * cub a b c * y^2 := by
        rw [he]
        unfold mid cub
        ring
      rw [eq]
      have hu : cub a b c ≠ 0 := by
        intro hh
        have h3 := cub_deg a b c
        simp [hh] at h3
      have hp : (2:F[X]) ≠ 0 := by
        rw [← map_ofNat (C : F →+* F[X]) 2]
        exact C_ne_zero.mpr h2
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp)) hu) (pow_ne_zero _ hy)
    · exact .inl (pow_ne_zero _ (sub_ne_zero.mpr he))
  have hx : x.natDegree ≤ ht x y := le_max_left _ _
  have hy : y.natDegree ≤ ht x y := le_max_right _ _
  obtain ⟨u,v,huv,hv,hd⟩ := conjugateRoot (D := 2 * ht x y + 2)
      (c := tail a b c x y) hq (by compute_degree!; omega)
      (by unfold mid; compute_degree!; omega)
      (by unfold tail; compute_degree!; omega) hrs h
  exact ⟨u,v,huv,turn hv,hd⟩

private lemma heightIneq {a b c : F} (h2 : (2:F) ≠ 0) {p d : ℕ}
    {x y : F[X]} (hxy : IsCoprime x y) (h : edge a b c x y (X^p) 1)
    (hd : ht x y + d ≤ 2*p+1) (m : ℕ) :
    m*d ≤ p + m^2 + m*p := by
  suffices key : ∀ n : ℕ, ∃ u v r s : F[X], IsCoprime u v ∧ IsCoprime r s ∧
      edge a b c u v r s ∧ ht u v + (n+1)*d ≤ p + (n+1)^2 + (n+1)*p ∧
      ht u v + d ≤ ht r s + p + 2*n+1 by
    cases m with
    | zero => simp
    | succ n =>
      obtain ⟨u,v,r,s,_,_,_,huv,_⟩ := key n
      exact le_trans (Nat.le_add_left _ _) huv
  intro n
  induction n with
  | zero =>
    have ht0 : ht (X^p : F[X]) 1 = p := by simp [ht,natDegree_pow]
    refine ⟨x,y,X^p,1,hxy,isCoprime_one_right,h,?_,?_⟩
    · nlinarith
    · omega
  | succ n ih =>
    obtain ⟨u,v,r,s,huv,hrs,he,hc,hdiff⟩ := ih
    obtain ⟨w,z,hwz,hw,hstep⟩ := walk h2 huv hrs he
    refine ⟨w,z,u,v,hwz,huv,hw,?_,by omega⟩
    nlinarith

private lemma traceSq {p t : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (ht : ∀ m : ℕ, m*(p+t) ≤ p + m^2 + m*p) : t^2 ≤ 4*p := by
  let k := t/2
  have hk : t = 2*k ∨ t = 2*k+1 := by unfold k; omega
  have h := ht k
  rcases hk with h' | h'
  · rw [h'] at h ⊢
    nlinarith
  · rw [h'] at h ⊢
    have hk2 : k*(k+1) ≤ p := by nlinarith
    have hne : k*(k+1) ≠ p := by
      intro hh
      have dv : k ∣ p := ⟨k+1,hh.symm⟩
      rcases (Nat.dvd_prime hp).mp dv with hk | hk
      · simp [hk] at hh
        exact hp2 hh.symm
      · have hpp := hp.two_le
        rw [hk] at hh
        nlinarith
    nlinarith [lt_of_le_of_ne hk2 hne]

private def start (a b c : F) (z w : F[X]) :=
  (z*X+C b)*(z+X) + 2*C a*z*X + 2*C c - 2*cub a b c*w

private lemma firstEdge {a b c : F} {z w : F[X]}
    (h : cub a b c*w^2 = z^3 + C a*z^2 + C b*z + C c) :
    edge a b c z 1 (start a b c z w) ((z-X)^2) ∧
    start a b c z w = cub a b c*(1-w)^2 - (z+X+C a)*(z-X)^2 := by
  constructor
  · unfold edge mid tail start cub
    unfold cub at h
    linear_combination 4 * (z-X)^2 * (X^3+C a*X^2+C b*X+C c)*h
  · unfold start cub
    unfold cub at h
    linear_combination -h

private lemma firstDegrees {a b c : F} {p : ℕ} (hp : 3 ≤ p) (ε : F) :
    ht (start a b c (X^p) (C ε*cub a b c^(p/2))) ((X^p-X)^2) ≤ 2*p+1 := by
  unfold ht start
  have hg := cub_deg a b c
  apply max_le
  · compute_degree!; rw [hg]; omega
  · compute_degree!; omega

private lemma firstSmaller {a b c : F} (h2 : (2:F) ≠ 0) {p d : ℕ}
    {U V : F[X]} (hv : V ≠ 0) (h : edge a b c (X^p) 1 U V)
    (hsize : ht U V ≤ 2*p + 1)
    (hd : ∃ G : F[X], G ∣ U ∧ G ∣ V ∧ G.natDegree = d) (m : ℕ) :
    m*d ≤ p + m^2 + m*p := by
  classical
  obtain ⟨G,hGU,hGV,hdeg⟩ := hd
  let t := GCDMonoid.gcd U V
  have ht0 : t ≠ 0 := gcd_ne_zero_of_right hv
  have htd : d ≤ t.natDegree := hdeg ▸ natDegree_le_of_dvd (dvd_gcd hGU hGV) ht0
  let u := U/t
  let v := V/t
  have eu : U = t*u := (EuclideanDomain.mul_div_cancel' ht0 (gcd_dvd_left U V)).symm
  have ev : V = t*v := (EuclideanDomain.mul_div_cancel' ht0 (gcd_dvd_right U V)).symm
  have ec : IsCoprime u v := isCoprime_div_gcd_div_gcd hv
  have eh : edge a b c (X^p) 1 u v := by
    unfold edge at *
    apply (mul_eq_zero.mp (show t^2 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ ht0)
    rw [eu,ev] at h
    linear_combination h
  apply heightIneq h2 ec (turn eh) _ m
  have evd : V.natDegree = t.natDegree + v.natDegree := by
    rw [ev]
    exact natDegree_mul ht0 (right_ne_zero_of_mul (ev ▸ hv))
  unfold ht at *
  by_cases hu0 : u = 0
  · rw [hu0,natDegree_zero,Nat.zero_max]
    omega
  have eud : U.natDegree = t.natDegree + u.natDegree := by
    rw [eu]
    exact natDegree_mul ht0 hu0
  omega

private def wt (p : ℕ) (ε z : F) : ℕ := by
  classical
  exact if z = 0 then 1 else if ε * z^(p/2) = 1 then 2 else 0

private lemma sum_wt {p : ℕ} [Fintype F] (hc : Fintype.card F = p)
    [Fact p.Prime] [CharP F p] (hp : 3 ≤ p) (h2 : (2:F) ≠ 0)
    (a b c ε : F) (he : ε^2 = 1) (m : ℕ) :
    m * ∑ x : F, wt p ε ((cub a b c).eval x) ≤ p + m^2 + m*p := by
  classical
  have hp' : Nat.Prime p := Fact.out
  have odd := hp'.odd_of_ne_two (by omega)
  let g := cub a b c
  let z : F[X] := X^p
  let w : F[X] := C ε * g^(p/2)
  have powF (x : F) : x^p = x := hc ▸ FiniteField.pow_card x
  have char : g * w^2 = z^3 + C a*z^2 + C b*z + C c := by
    have ht : p / 2 * 2 + 1 = p := by obtain ⟨k,hk⟩ := odd; omega
    have hh : g*w^2 = g^p := by
      unfold w
      rw [mul_pow,← map_pow,he,map_one,one_mul,← pow_mul,← pow_succ',ht]
    rw [hh]
    unfold g z cub
    simp only [add_pow_char _ _ p,mul_pow,← map_pow,powF]
    ring
  obtain ⟨h,eq⟩ := firstEdge char
  apply firstSmaller h2 (pow_ne_zero 2 (X_pow_sub_X_ne_zero hp'.one_lt))
    h (firstDegrees hp ε) _ m
  let e := fun x : F => wt p ε (g.eval x)
  let f := fun x : F => (X - C x) ^ (e x)
  have hcop : (↑(Finset.univ : Finset F) : Set F).Pairwise (Function.onFun IsCoprime f) := by
    intro x _ y _ hxy
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))).pow
  have guard (x : F) : f x ∣ (z-X)^2 := by
    have hdiv : X - C x ∣ z-X := dvd_iff_isRoot.mpr (by simp [IsRoot,z,powF])
    have ee : e x ≤ 2 := by
      unfold e wt
      split_ifs <;> decide
    exact dvd_trans (pow_dvd_pow _ ee) (pow_dvd_pow_of_dvd hdiv 2)
  refine ⟨∏ x, f x, Finset.prod_dvd_of_coprime hcop ?_,
    Finset.prod_dvd_of_coprime hcop (fun x _ => guard x),?_⟩
  · intro x _
    rw [eq]
    refine dvd_sub ?_ (dvd_mul_of_dvd_right (guard x) _)
    change (X-C x)^wt p ε (g.eval x) ∣ g * (1-w)^2
    unfold wt
    split_ifs with hz hy
    · rw [pow_one]
      exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr hz) _
    · have hw : X - C x ∣ 1-w := dvd_iff_isRoot.mpr (by simp [IsRoot,w,hy])
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw _) _
    · simp
  · rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero i))]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
    rfl

private lemma weightPair {p : ℕ} [Fintype F] (hc : Fintype.card F = p)
    (hr : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (z : F) :
    Nat.card {y : F // y^2 = z} = wt p 1 z ∧ wt p 1 z + wt p (-1) z = 2 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold wt
  by_cases hz : z = 0
  · have ex : Finset.univ.filter (fun y : F => y^2 = z) = {0} := by ext; simp [hz]
    rw [ex]
    simp [hz]
  have hn : - (1:F) ≠ 1 := by
    intro eq
    apply h2
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp eq
  have hs : IsSquare z ↔ z^(p/2) = 1 := by
    rw [← hc]
    exact FiniteField.isSquare_iff hr hz
  rcases (show z^(p/2) = 1 ∨ z^(p/2) = -1 by rw [← hc]; exact FiniteField.pow_dichotomy hr hz) with h | h
  · obtain ⟨r,he⟩ := (hs.mpr h).exists_sq z
    have hr' : r ≠ -r := by
      intro hu
      have er : 2*r = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hu.symm
      exact hz (by rw [he,(mul_eq_zero.mp er).resolve_left h2]; simp)
    have seteq : Finset.univ.filter (fun y : F => y^2 = z) = {r,-r} := by
      ext y
      simp [he,sq_eq_sq_iff_eq_or_eq_neg]
    simp [seteq,hr',hz,h,hn]
  · have ns : ¬ IsSquare z := fun hh => hn (h.symm.trans (hs.mp hh))
    have seteq : Finset.univ.filter (fun y : F => y^2 = z) = ∅ := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun e => ns ((isSquare_iff_exists_sq z).mpr ⟨y,e.symm⟩)
    simp [seteq,hz,h,hn]

private lemma countPoints [Fintype F] (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point = (∑ x : F, Nat.card {y : F // W.Nonsingular x y}) + 1 := by
  classical
  let f : W.Point ≃ Option (Σ x : F, {y : F // W.Nonsingular x y}) :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x,y,h⟩
      invFun := fun u => match u with
        | none => .zero
        | some ⟨x,y,h⟩ => .some x y h
      left_inv := by intro P; cases P <;> rfl
      right_inv := by rintro (_|⟨x,y,h⟩) <;> rfl }
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,
      Nat.card_sigma]

private lemma toCubic [Fintype F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (h2 : (2:F) ≠ 0) :
    ∃ a b c : F, Nat.card W.Point = (∑ x : F, Nat.card {y : F // y^2 = (cub a b c).eval x}) + 1 := by
  let a := W.a₂ + (W.a₁/2)^2
  let b := W.a₄ + W.a₁*W.a₃/2
  let c := W.a₆ + (W.a₃/2)^2
  refine ⟨a,b,c,?_⟩
  rw [countPoints]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  let d := (W.a₁*x + W.a₃)/2
  have hy (y : F) : W.Nonsingular x y ↔ (y+d)^2 = (cub a b c).eval x := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
        WeierstrassCurve.Affine.equation_iff]
    simp only [d,cub,a,b,c,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    field_simp
    constructor
    · intro h
      linear_combination 4*h
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 h2)
      linear_combination h
  apply Nat.card_congr
  exact { toFun := fun y => ⟨y.val+d,(hy _).mp y.property⟩
          invFun := fun y => ⟨y.val-d,(hy _).mpr (by simpa using y.property)⟩
          left_inv := by intro y; ext; simp
          right_inv := by intro y; ext; simp }

open WeierstrassCurve

private lemma cardEstimate {F : Type} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    0 < Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let := Fintype.ofFinite F
  have hc (x : F) : ∃ P : W.Point, ∀ Q : W.Point, Q.xRep = ![x,1] → Q = P ∨ Q = -P := by
    by_cases h : ∃ P : W.Point, P.xRep = ![x,1]
    · obtain ⟨P,hP⟩ := h
      exact ⟨P,fun Q hQ => Affine.Point.xRep_eq_xRep_iff.mp (hQ.trans hP.symm)⟩
    · exact ⟨0,fun Q hQ => False.elim (h ⟨Q,hQ⟩)⟩
  choose R hR using hc
  let f : Option (Bool × F) → W.Point := fun u => match u with
    | none => 0
    | some (false,x) => R x
    | some (true,x) => -R x
  have hf : Function.Surjective f := by
    intro P
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      rcases hR x _ (Affine.Point.xRep_some h) with e | e
      · exact ⟨some (false,x), e.symm⟩
      · exact ⟨some (true,x), e.symm⟩
  let := Finite.of_surjective f hf
  exact ⟨Nat.card_pos,by simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hf⟩

lemma frobeniusBound {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hc : Nat.card F = p) (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    ((p:ℤ) + 1 - Nat.card W.Point)^2 ≤ 4*p := by
  classical
  have hp : Nat.Prime p := Fact.out
  obtain he|hne := eq_or_ne p 2
  · have hv := cardEstimate W
    have hh : -2 ≤ (p:ℤ)+1-Nat.card W.Point ∧ (p:ℤ)+1-Nat.card W.Point ≤ 2 := by omega
    nlinarith
  let _ := Fintype.ofFinite F
  have hc' : Fintype.card F = p := by rwa [← Nat.card_eq_fintype_card]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  have h2 : (2:F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  obtain ⟨a,b,c,h⟩ := toCubic W h2
  let S := fun ε : F => ∑ x : F, wt p ε ((cub a b c).eval x)
  have hS : Nat.card W.Point = S 1 + 1 := by
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (weightPair hc' hr h2 _).1
  have hadd : S 1 + S (-1) = 2*p := by
    unfold S
    rw [← Finset.sum_add_distrib]
    simp_rw [fun z => (weightPair hc' hr h2 z).2]
    simp [hc',mul_comm]
  let t : ℤ := (p:ℤ)+1-Nat.card W.Point
  have hsq : t.natAbs^2 ≤ 4*p := by
    apply traceSq hp hne
    by_cases hu : p ≤ S 1
    · have hx : p + t.natAbs = S 1 := by unfold t; omega
      rw [hx]
      exact sum_wt hc' hp3 h2 a b c 1 (by simp)
    · have hx : p + t.natAbs = S (-1) := by unfold t; omega
      rw [hx]
      exact sum_wt hc' hp3 h2 a b c (-1) (by simp)
  change t^2 ≤ 4*p
  have ht' : (↑t.natAbs : ℤ)^2 ≤ 4*p := by exact_mod_cast hsq
  simpa using ht'

end
end TraceBound

namespace LocalComparison
noncomputable section
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
variable {R S K L : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
  [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]

private lemma invScaling (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [hW : W.IsMinimal R] [W.IsElliptic]
    (C : VariableChange K) (hC : (C • W).IsIntegral R) :
    ∃ r : R, algebraMap R K r = ↑C.u⁻¹ := by
  let v := maximalIdeal R
  have h : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    simpa only [one_smul] using hW.val_Δ_maximal.le (j := C) hC
  have h' := Subtype.coe_le_coe.mpr h
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ,map_mul,map_pow] at h'
  have hv : 0 < v.valuation K W.Δ :=
    Valuation.pos_iff _ |>.mpr (by rw [← W.coe_Δ']; exact W.Δ'.ne_zero)
  have hle := (mul_le_iff_le_one_left hv).mp h'
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) K
  intro u
  have hu : u = v := HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal u.isMaximal)
  rw [hu]
  exact le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) zero_le_one (by simpa using hle)

omit [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [IsFractionRing R K] [IsFractionRing S L] in
private lemma liftIntegral (e : R ≃+* S) (f : K ≃+* L)
    (comm : ∀ x, f (algebraMap R K x) = algebraMap S L (e x))
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    (W.map f.toRingHom).IsIntegral S := by
  have eq : f.toRingHom.comp (algebraMap R K) = (algebraMap S L).comp e.toRingHom :=
    RingHom.ext comm
  refine ⟨(W.integralModel R).map e.toRingHom,?_⟩
  change W.map _ = WeierstrassCurve.map _ (algebraMap S L)
  rw [map_map,← eq,← map_map]
  exact congrArg (fun V => V.map f.toRingHom) (baseChange_integralModel_eq R W).symm

private lemma changeReduction (e : R ≃+* S) (f : K ≃+* L)
    (comm : ∀ x, f (algebraMap R K x) = algebraMap S L (e x))
    (W : WeierstrassCurve K) [W.IsMinimal R] [W.IsElliptic]
    (V : WeierstrassCurve L) [V.IsMinimal S] [V.IsElliptic]
    (C : VariableChange L) (hC : C • W.map f.toRingHom = V) :
    ∃ D : VariableChange (IsLocalRing.ResidueField S),
      D • (W.reduction R).map (IsLocalRing.ResidueField.mapEquiv e).toRingHom = V.reduction S := by
  have hi := liftIntegral e f comm W
  have comm' (y : S) : f.symm (algebraMap S L y) = algebraMap R K (e.symm y) := by
    apply f.injective
    rw [RingEquiv.apply_symm_apply,comm,RingEquiv.apply_symm_apply]
  have hj := liftIntegral e.symm f.symm comm' V
  have he : C.map f.symm.toRingHom • W = V.map f.symm.toRingHom := by
    rw [← hC,← map_variableChange,map_map,
      RingEquiv.symm_toRingHom_comp_toRingHom,map_id]
  obtain ⟨v,hv⟩ := invScaling R (C.map f.symm.toRingHom)
    (W := W) (by rw [he]; exact hj)
  have hu : algebraMap S L (e v) = ↑C.u⁻¹ := by
    rw [← comm,hv]
    change f (f.symm ↑C.u⁻¹) = _
    simp
  obtain ⟨w,hw⟩ := invScaling S (C⁻¹) (W := V) (by
    rw [← hC,inv_smul_smul]; exact hi)
  have hw' : algebraMap S L w = C.u := by
    rw [hw]
    change (↑(C.u⁻¹)⁻¹:L) = _
    simp
  have huv : w * e v = 1 := by
    apply IsFractionRing.injective S L
    rw [map_mul,hw',hu,map_one]
    simp
  let u : Sˣ := ⟨w,e v,huv,(mul_comm (e v) w).trans huv⟩
  obtain ⟨D,hD⟩ := variableChange_integral_of_u_integral (u := u) hC hw'
  have Eq : D • (integralModel R W).map e.toRingHom = integralModel S V := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S L)
    dsimp only
    rw [← map_variableChange,map_map]
    have e' : f.toRingHom.comp (algebraMap R K) = (algebraMap S L).comp e.toRingHom :=
      RingHom.ext comm
    rw [← e',← map_map]
    change D.baseChange L • ((integralModel R W).baseChange K).map f.toRingHom =
      (integralModel S V).baseChange L
    rw [hD,baseChange_integralModel_eq,baseChange_integralModel_eq,hC]
  refine ⟨D.map (IsLocalRing.residue S),?_⟩
  have E' : (IsLocalRing.ResidueField.mapEquiv e).toRingHom.comp (IsLocalRing.residue R) =
      (IsLocalRing.residue S).comp e.toRingHom :=
    RingHom.ext (IsLocalRing.ResidueField.map_residue (e : R →+* S))
  unfold reduction
  rw [map_map,E',← map_map,map_variableChange,Eq]

open Polynomial

private def tangent {T : Type} [CommRing T] (W : WeierstrassCurve T) :=
  C W.c₄ * X^2 + C (W.a₁ * W.c₄) * X - C (54*W.b₆ - 3*W.b₂*W.b₄ + W.a₂*W.c₄)

private lemma tangent_map {T U : Type} [CommRing T] [CommRing U]
    (W : WeierstrassCurve T) (f : T →+* U) :
    tangent (W.map f) = (tangent W).map f := by
  simp [tangent,map_ofNat]

set_option maxHeartbeats 600000 in
private lemma tangent_change {F : Type} [Field F] (W : WeierstrassCurve F)
    (D : VariableChange F) :
    (tangent (D • W)).comp (C (↑D.u⁻¹:F) * (X-C D.s)) =
      C ((↑D.u⁻¹:F)^6) * tangent W := by
  simp only [tangent,variableChange_a₁,variableChange_a₂,variableChange_c₄,
    variableChange_b₂,variableChange_b₄,variableChange_b₆,
    Polynomial.add_comp,mul_comp,pow_comp,C_comp,X_comp,sub_comp]
  unfold WeierstrassCurve.c₄
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat]
  ring

private lemma splitBack {F : Type} [Field F] (W : WeierstrassCurve F)
    (D : VariableChange F) (h : (tangent (D • W)).Splits) :
    (tangent W).Splits := by
  have he := h.comp_of_natDegree_le_one (g := C (↑D.u⁻¹:F) * (X-C D.s)) (by compute_degree!)
  rw [tangent_change] at he
  have h' := (Splits.C ((D.u:F)^6)).mul he
  rwa [← mul_assoc,← map_mul,← mul_pow,Units.mul_inv,one_pow,map_one,one_mul] at h'

private lemma splitIff {F G : Type} [Field F] [Field G] (W : WeierstrassCurve F)
    (e : F ≃+* G) (D : VariableChange G) :
    (tangent W).Splits ↔ (tangent (D • W.map e.toRingHom)).Splits := by
  constructor
  · intro h
    apply splitBack _ D⁻¹
    rw [inv_smul_smul,tangent_map]
    exact h.map _
  · intro h
    have he := (splitBack _ D h).map e.symm.toRingHom
    rwa [tangent_map,Polynomial.map_map,RingEquiv.symm_toRingHom_comp_toRingHom,
      Polynomial.map_id] at he

private lemma cardMap {F G : Type} [Field F] [Field G] (W : WeierstrassCurve F)
    (e : F ≃+* G) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  apply Nat.card_congr
  refine W.toAffine.nonsingularPointEquiv.trans (Equiv.trans ?_
    ((W.map e.toRingHom).toAffine.nonsingularPointEquiv).symm)
  refine Equiv.optionCongr (Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) ?_)
  exact fun z => (Affine.map_nonsingular W (f := e.toRingHom) e.injective z.1 z.2).symm

private lemma cardChange {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (D : VariableChange F) :
    Nat.card W.toAffine.Point = Nat.card (D • W).toAffine.Point := by
  let e : F × F ≃ F × F :=
    { toFun := fun z => (z.1 * (D.u:F)^2 + D.r, z.2 * (D.u:F)^3 + z.1 * D.s * (D.u:F)^2 + D.t)
      invFun := fun z => ((z.1-D.r)/(D.u:F)^2,(z.2-D.t-(z.1-D.r)*D.s)/(D.u:F)^3)
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  symm
  apply Nat.card_congr
  refine (D • W).toAffine.nonsingularPointEquiv.trans (Equiv.trans ?_
    W.toAffine.nonsingularPointEquiv.symm)
  refine Equiv.optionCongr (Equiv.subtypeEquiv e ?_)
  rintro ⟨x,y⟩
  rw [← Affine.equation_iff_nonsingular,← Affine.equation_iff_nonsingular,
    Affine.equation_iff_variableChange,Affine.equation_iff_variableChange (W := W.toAffine),
    Affine.equation_zero,Affine.equation_zero]
  simp only [toAffine,← mul_smul,VariableChange.mul_def,variableChange_a₆]
  simp [e]

open Polynomial

private def redPoly {F : Type} [Field F] (W : WeierstrassCurve F) : ℤ[X] := by
  classical
  let q : ℤ := Nat.card F
  exact if W.IsElliptic then 1 - C (q+1-Nat.card W.toAffine.Point)*X + C q*X^2
    else if W.c₄ ≠ 0 then (if (tangent W).Splits then 1-X else 1+X)
    else 1

private lemma polyEq {F G : Type} [Field F] [Field G] (W : WeierstrassCurve F)
    (e : F ≃+* G) (D : VariableChange G) :
    redPoly W = redPoly (D • W.map e.toRingHom) := by
  classical
  have he : (D • W.map e.toRingHom).IsElliptic ↔ W.IsElliptic := by
    simp [isElliptic_iff,variableChange_Δ]
  have hc : (D • W.map e.toRingHom).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by
    simp [variableChange_c₄]
  unfold redPoly
  simp only [he,hc,← splitIff W e D,← Nat.card_congr e.toEquiv]
  split_ifs with h
  · have hh := (cardMap W e).trans (cardChange (W.map e.toRingHom) D)
    rw [hh]
  all_goals rfl

private lemma mult_iff (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hW : W.IsMinimal R] (hb : ¬W.HasGoodReduction R) :
    W.HasMultiplicativeReduction R ↔ (W.reduction R).c₄ ≠ 0 := by
  have hbad : (maximalIdeal R).valuation K W.Δ < 1 := by
    rw [hasGoodReduction_iff] at hb
    have h := (maximalIdeal R).valuation_le_one (K := K) (integralModel R W).Δ
    change (maximalIdeal R).valuation K (algebraMap R K (integralModel R W).Δ) ≤ 1 at h
    rw [integralModel_Δ_eq] at h
    exact h.lt_of_ne (fun he => hb ⟨hW,he⟩)
  rw [hasMultiplicativeReduction_iff,reduction,map_c₄,← integralModel_c₄_eq R W]
  simp only [hW,hbad,true_and,ne_eq,IsLocalRing.residue_eq_zero_iff]
  have e := (maximalIdeal R).valuation_lt_one_iff_mem (K := K) (integralModel R W).c₄
  change (maximalIdeal R).valuation K (algebraMap R K (integralModel R W).c₄) < 1 ↔
    (integralModel R W).c₄ ∈ IsLocalRing.maximalIdeal R at e
  rw [← e,not_lt]
  exact ((maximalIdeal R).valuation_le_one (K := K) _).ge_iff_eq.symm

private lemma redEq (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    W.localPolynomial R = redPoly ((W.minimal R).reduction R) := by
  classical
  let V := W.minimal R
  have hsplit : V.HasSplitMultiplicativeReduction R ↔
      V.HasMultiplicativeReduction R ∧ (tangent (V.reduction R)).Splits := by
    rw [hasSplitMultiplicativeReduction_iff,reduction,tangent_map]
    exact ⟨fun ⟨h,h'⟩ => ⟨h,h'⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩
  have hg := hasGoodReduction_iff_isElliptic_reduction (W := V) R
  unfold localPolynomial redPoly
  dsimp only
  dsimp only [V] at hg hsplit
  by_cases h : (W.minimal R).HasGoodReduction R
  · simp only [← hg,ite_eq_left h]
  · simp only [← hg,hsplit,← mult_iff R _ h,ite_eq_right h]
    split_ifs <;> grind

private lemma localEq (e : R ≃+* S) (f : K ≃+* L)
    (comm : ∀ x, f (algebraMap R K x) = algebraMap S L (e x))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    W.localPolynomial R = (W.map f.toRingHom).localPolynomial S := by
  let A := (W.exists_isMinimal R).choose
  let B := ((W.map f.toRingHom).exists_isMinimal S).choose
  have eq : (B * (A.map f.toRingHom)⁻¹) • (W.minimal R).map f.toRingHom =
      (W.map f.toRingHom).minimal S := by
    change (B * (A.map f.toRingHom)⁻¹) • (A • W).map f.toRingHom = B • W.map f.toRingHom
    rw [← map_variableChange,mul_smul,inv_smul_smul]
  have hw : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  have hv : ((W.map f.toRingHom).minimal S).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨D,hD⟩ := changeReduction e f comm _ _ _ eq
  rw [redEq,redEq,← hD]
  exact polyEq _ _ _

open NumberField Rat.HeightOneSpectrum Polynomial

def poly (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  letI : Fact (p:ℕ).Prime := ⟨p.property⟩
  (E.baseChange (Padic (p:ℕ))).localPolynomial (PadicInt (p:ℕ))

def locSer (E : WeierstrassCurve ℚ) (p : Nat.Primes) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (poly E p) 1

def place : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := primesEquiv

set_option maxHeartbeats 1000000 in
private lemma atPlace (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ)) :
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
      ArithmeticFunction.ofPowerSeries (place v : ℕ) (locSer E (place v)) := by
  let : Fact (primesEquiv v:ℕ).Prime := ⟨(primesEquiv v).property⟩
  have : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  let e := (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let f := (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  have h := localEq e f (fun _ => rfl) (E.baseChange (v.adicCompletion ℚ))
  have h' : (E.baseChange (v.adicCompletion ℚ)).map f.toRingHom =
      E.baseChange (Padic (primesEquiv v)) :=
    E.map_baseChange (adicCompletion.padicEquiv v).toAlgEquiv.toAlgHom
  rw [h'] at h
  have eq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (place v : ℕ) := by
    rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv,
        Nat.card_congr PadicInt.residueField.toEquiv,Nat.card_zmod]
    rfl
  unfold localEulerFactor localPowerSeries
  rw [eq,h]
  rfl

lemma formalEuler (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.LFunction = ArithmeticFunction.eulerProduct (fun v =>
      ArithmeticFunction.ofPowerSeries (place v : ℕ) (locSer E (place v))) := by
  unfold WeierstrassCurve.LFunction
  exact congrArg ArithmeticFunction.eulerProduct (funext (atPlace E))

open Polynomial

lemma polyShape (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    ∃ a b : ℤ, poly E p = 1 - C a * X + C b * X^2 ∧
      (b = (p : ℕ) ∧ a^2 ≤ 4 * (p : ℕ) ∨ b = 0 ∧ |a| ≤ 1) := by
  classical
  let : Fact (p:ℕ).Prime := ⟨p.property⟩
  let V := (E.baseChange (Padic (p:ℕ))).minimal (PadicInt (p:ℕ))
  let W := V.reduction (PadicInt (p:ℕ))
  let Y := W.map PadicInt.residueField.toRingHom
  have he : poly E p = redPoly Y := by
    unfold poly
    rw [redEq]
    exact (polyEq W PadicInt.residueField 1).trans (by rw [one_smul])
  rw [he]
  unfold redPoly
  rw [Nat.card_zmod]
  by_cases h : Y.IsElliptic
  · refine ⟨_,_,ite_eq_left h,.inl ⟨rfl,?_⟩⟩
    exact TraceBound.frobeniusBound (Nat.card_zmod (p:ℕ)) Y.toAffine
  · rw [ite_eq_right h]
    split_ifs
    · exact ⟨1,0,by simp,.inr ⟨rfl,by decide⟩⟩
    · exact ⟨-1,0,by simp,.inr ⟨rfl,by decide⟩⟩
    · exact ⟨0,0,by simp,.inr ⟨rfl,by decide⟩⟩

end
end LocalComparison

namespace SeriesStep
noncomputable section
open WeierstrassCurve LocalComparison ArithmeticFunction Filter Finset

private lemma ccone (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    (locSer E p).constantCoeff = 1 := by
  simp [locSer,PowerSeries.constantCoeff_invOfUnit]

private lemma mult (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.LFunction.IsMultiplicative := by
  rw [formalEuler]
  exact isMultiplicative_eulerProduct _ fun v =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ (place v).property.isPrimePow _ (ccone E _)

private lemma ignoreOther {p q : Nat.Primes} (hpq : q ≠ p) (k : ℕ)
    (f : ArithmeticFunction ℤ) (g : PowerSeries ℤ) (hg : g.constantCoeff = 1) :
    (ofPowerSeries (q:ℕ) g * f) ((p:ℕ)^k) = f ((p:ℕ)^k) := by
  conv => rhs; rw [← one_mul f]
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  congr 1
  by_cases hn : d.1 = 1
  · simp [hn,hg]
  rw [one_apply_ne hn,ofPowerSeries_apply q.property.one_lt,Function.extend_apply',Pi.zero_apply]
  rintro ⟨i,hi⟩
  have hi0 : i ≠ 0 := by intro h; apply hn; rw [← hi,h,pow_zero]
  have hdq : (q:ℕ) ∣ d.1 := hi ▸ dvd_pow_self (q:ℕ) hi0
  have hdp := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hd)
  have h := q.property.dvd_of_dvd_pow (hdq.trans hdp)
  exact hpq (Subtype.ext ((p.property.dvd_iff_eq q.property.ne_one).mp h).symm)

private lemma atPower (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p:ℕ)^k) = PowerSeries.coeff k (locSer E p) := by
  classical
  let q := fun v => (place v:ℕ)
  have hin : Function.Injective q := fun _ _ e => place.injective (Subtype.ext e)
  let _ : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage hin.injOn⟩
  let f := fun v => ofPowerSeries (q v) (locSer E (place v))
  have st := tendsTo_eulerProduct_ofPowerSeries q (fun v => locSer E (place v))
    (fun v => ccone E (place v)) ((p:ℕ)^k)
  obtain ⟨s,hs,hm⟩ := (st.and (eventually_ge_atTop ({place.symm p} : Finset _))).exists
  rw [formalEuler,← hs]
  change (∏ v ∈ s, f v) _ = _
  rw [← Finset.prod_erase_mul s f (Finset.singleton_subset_iff.mp hm)]
  have key (t : Finset _) (ht : place.symm p ∉ t) :
      ((∏ v ∈ t, f v) * f (place.symm p)) ((p:ℕ)^k) = PowerSeries.coeff k (locSer E p) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [prod_empty,one_mul]
      unfold f q
      rw [Equiv.apply_symm_apply,ofPowerSeries_apply_pow p.property.one_lt]
    | @insert v t hv ih =>
      rw [prod_insert hv,mul_assoc]
      have hne : place v ≠ p := fun e => ht (mem_insert.mpr (.inl (by rw [← e,Equiv.symm_apply_apply])))
      rw [show (f v * ((∏ w ∈ t, f w) * f (place.symm p))) ((p:ℕ)^k) = _ from
        ignoreOther hne k _ _ (ccone E _)]
      exact ih (fun h => ht (mem_insert_of_mem h))
  exact key _ (notMem_erase _ _)

private lemma rootsOfBound (p : Nat.Primes) (a b : ℤ)
    (h : b = (p : ℕ) ∧ a^2 ≤ 4 * (p : ℕ) ∨ b = 0 ∧ |a| ≤ 1) :
    ∃ α β : ℂ, ‖α‖ ≤ Real.sqrt (p:ℕ) ∧ ‖β‖ ≤ Real.sqrt (p:ℕ) ∧
      α + β = a ∧ α * β = b := by
  rcases h with ⟨rfl',ha⟩ | ⟨rfl,ha⟩
  · subst b
    let x : ℝ := a / 2
    have hx : x^2 ≤ (p:ℕ) := by
      have h' : (a:ℝ)^2 ≤ 4*(p:ℕ) := by exact_mod_cast ha
      unfold x
      nlinarith
    let y := Real.sqrt ((p:ℕ) - x^2)
    have hy : y^2 = (p:ℕ) - x^2 := Real.sq_sqrt (sub_nonneg.mpr hx)
    have he {u : ℝ} (hu : u^2 = y^2) : ‖(⟨x,u⟩:ℂ)‖ ≤ Real.sqrt (p:ℕ) := by
      apply Real.le_sqrt_of_sq_le
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp
      nlinarith
    refine ⟨⟨x,y⟩,⟨x,-y⟩,he rfl,he (neg_sq _),?_,?_⟩
    · apply Complex.ext <;> simp [x]
    · apply Complex.ext <;> simp <;> nlinarith
  · refine ⟨(a:ℂ),0,?_,by simp,by simp,by simp⟩
    rw [Complex.norm_intCast]
    have h' : |(a:ℝ)| ≤ 1 := by exact_mod_cast ha
    have hp : (1:ℝ) ≤ ↑(p:ℕ) := by exact_mod_cast p.property.one_le
    exact h'.trans (Real.le_sqrt_of_sq_le (by simpa using hp))

open PowerSeries

private def geo (α : ℂ) : PowerSeries ℂ := mk fun i => α^i

private lemma invGeo (α : ℂ) : (1-C α*X) * geo α = 1 := by
  have hm : (1-C α*X) * geo α = geo α - (C α*geo α)*X^1 := by ring
  rw [hm]
  apply PowerSeries.ext
  intro k
  rw [map_sub,coeff_mul_X_pow',coeff_one]
  cases k <;> simp [geo,coeff_C_mul,pow_succ',coeff_mk]

private def denVal (E : WeierstrassCurve ℚ) (p : Nat.Primes) (z : ℂ) :=
  (poly E p).eval₂ (Int.castRingHom ℂ) z

private lemma rootForm (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∃ α β : ℂ, ‖α‖ ≤ Real.sqrt (p:ℕ) ∧ ‖β‖ ≤ Real.sqrt (p:ℕ) ∧
    (∀ z : ℂ, denVal E p z = (1-α*z)*(1-β*z)) ∧
    ∀ k : ℕ, (E.LFunction ((p:ℕ)^k) : ℂ) =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal k, α^d.1 * β^d.2 := by
  obtain ⟨a,b,h,hab⟩ := polyShape E p
  obtain ⟨α,β,hα,hβ,hs,hm⟩ := rootsOfBound p a b hab
  refine ⟨α,β,hα,hβ,?_,?_⟩
  · intro z
    simp only [denVal,h,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_one,
      Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X,
      Int.coe_castRingHom,← hs,← hm]
    ring
  intro k
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have eq : PowerSeries.map φ (poly E p : PowerSeries ℤ) = (1-C α*X)*(1-C β*X) := by
    rw [h]
    simp only [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_pow,Polynomial.coe_C,Polynomial.coe_X,map_add,map_sub,map_one,map_mul,map_pow,
      map_C,map_X,φ,Int.coe_castRingHom,← hs,← hm]
    ring
  have hcc : constantCoeff (poly E p : PowerSeries ℤ) = (↑(1 : ℤˣ):ℤ) := by
    rw [h]
    simp
  have egi : PowerSeries.map φ (locSer E p) = geo α * geo β := by
    have hi := congrArg (PowerSeries.map φ) (invOfUnit_mul _ _ hcc)
    rw [map_mul,map_one,eq] at hi
    have hj : ((1-C α*X)*(1-C β*X))*(geo α*geo β) = 1 := by
      rw [mul_mul_mul_comm,invGeo,invGeo,one_mul]
    exact left_inv_eq_right_inv hi hj
  rw [atPower]
  change φ _ = _
  rw [← coeff_map,egi,coeff_mul]
  simp only [geo,coeff_mk]

private lemma coeffBound (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :
    ‖(E.LFunction n : ℂ)‖ ≤ (sigma 0 n : ℝ) * Real.sqrt n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    obtain ⟨α,β,hα,hβ,_,hc⟩ := rootForm E ⟨p,hp⟩
    change ∀ k : ℕ, (E.LFunction (p^k) : ℂ) = _ at hc
    change ‖α‖ ≤ Real.sqrt p at hα
    change ‖β‖ ≤ Real.sqrt p at hβ
    rw [hc,sigma_zero_apply,Nat.divisors_prime_pow hp,card_map,card_range]
    let r := Real.sqrt p
    have hr : Real.sqrt ((p^k:ℕ) : ℝ) = r^k := by
      rw [Nat.cast_pow]
      have he : (r^k)^2 = (p:ℝ)^k := by
        rw [← pow_mul,mul_comm,pow_mul]
        exact congrArg (· ^ k) (Real.sq_sqrt (Nat.cast_nonneg p))
      rw [← he,Real.sqrt_sq (by unfold r; positivity)]
    rw [hr]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ _d ∈ HasAntidiagonal.antidiagonal k, r^k := by
        refine sum_le_sum fun d hd => ?_
        have e := HasAntidiagonal.mem_antidiagonal.mp hd
        rw [norm_mul,norm_pow,norm_pow,← e,pow_add]
        gcongr
      _ = _ := by rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
  | coprime a b _ _ h ha hb =>
    rw [(mult E).map_mul_of_coprime h,isMultiplicative_sigma.map_mul_of_coprime h,
      Nat.cast_mul,Nat.cast_mul,Int.cast_mul,norm_mul,Real.sqrt_mul (by positivity)]
    rw [mul_mul_mul_comm (sigma 0 a : ℝ)]
    exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

private lemma convergence (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : ℂ)
    (hs : 3/2 < s.re) : Summable (fun n => ‖LSeries.term (fun i => (E.LFunction i:ℂ)) s n‖) := by
  let z : ℂ := (s.re - 1/2 : ℝ)
  have hz : 1 < z.re := by simp only [z,Complex.ofReal_re]; linarith
  have hzeta : LSeriesSummable (fun i => (↑zeta : ArithmeticFunction ℂ) i) z :=
    LSeriesSummable_zeta_iff.mpr hz
  have hsum : LSeriesSummable (fun i => (↑(sigma 0) : ArithmeticFunction ℂ) i) z := by
    rw [← zeta_mul_pow_eq_sigma,pow_zero_eq_zeta,natCoe_mul]
    exact ArithmeticFunction.LSeriesSummable_mul hzeta hzeta
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Summable.norm hsum)
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  split
  · exact le_rfl
  next hn =>
    change ‖(E.LFunction n:ℂ)‖ / _ ≤ ‖(sigma 0 n:ℂ)‖ / _
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.norm_natCast,show z.re = s.re - 1/2 by rfl, Real.rpow_sub hn',
      ← Real.sqrt_eq_rpow,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (coeffBound E n) (by positivity)

private def term (E : WeierstrassCurve ℚ) (s : ℂ) :=
  LSeries.term (fun i => (E.LFunction i : ℂ)) s

private lemma termEq (E : WeierstrassCurve ℚ) (s : ℂ) (n : ℕ) :
    term E s n = (E.LFunction n : ℂ) * (n:ℂ)^(-s) := by
  by_cases hn : n = 0
  · simp [hn,term]
  rw [term,LSeries.term_of_ne_zero hn,Complex.cpow_neg,div_eq_mul_inv]

private lemma evalLocal (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : ℂ) (hs : 3/2 < s.re)
    (p : Nat.Primes) :
    (denVal E p (((p:ℕ):ℂ)^(-s)))⁻¹ = ∑' k : ℕ, term E s ((p:ℕ)^k) := by
  obtain ⟨α,β,hα,hβ,he,hc⟩ := rootForm E p
  let z := ((p:ℕ):ℂ)^(-s)
  have small (γ : ℂ) (hγ : ‖γ‖ ≤ Real.sqrt (p:ℕ)) : ‖γ*z‖ < 1 := by
    have hp : (1:ℝ) < ↑(p:ℕ) := by exact_mod_cast p.property.one_lt
    have hp' : (0:ℝ) < ↑(p:ℕ) := by linarith
    rw [norm_mul,show ‖z‖ = ((p:ℕ):ℝ)^(-s.re) by
      unfold z; rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγ (by positivity)) ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp']
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hα' := small α hα
  have hβ' := small β hβ
  rw [he,mul_inv,← tsum_geometric_of_norm_lt_one hα',← tsum_geometric_of_norm_lt_one hβ',
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_geometric_of_norm_lt_one hα').norm (summable_geometric_of_norm_lt_one hβ').norm]
  apply tsum_congr
  intro k
  rw [termEq,hc,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,sum_mul]
  apply sum_congr rfl
  intro d hd
  have e := HasAntidiagonal.mem_antidiagonal.mp hd
  rw [← e,pow_add,mul_pow,mul_pow]
  exact mul_mul_mul_comm _ _ _ _

lemma result (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : ℂ) (hs : 3/2 < s.re) :
    HasProd (fun p : Nat.Primes => (denVal E p (((p:ℕ):ℂ)^(-s)))⁻¹) (E.LSeries s) := by
  simp_rw [evalLocal E s hs]
  have hone : term E s 1 = 1 := by simp [termEq,(mult E).map_one]
  have hmul {m n : ℕ} (h : m.Coprime n) : term E s (m*n) = term E s m * term E s n := by
    have hpow : ((m:ℂ) * (n:ℂ))^(-s) = (m:ℂ)^(-s) * (n:ℂ)^(-s) := by
      simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
    rw [termEq,termEq,termEq,(mult E).map_mul_of_coprime h,Int.cast_mul,
      Nat.cast_mul,hpow,mul_mul_mul_comm]
  exact EulerProduct.eulerProduct_hasProd (f := term E s) hone hmul
    (convergence E s hs) (by simp [termEq])

end
end SeriesStep

theorem Conjectures.Bsd.EulerProductRational : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
      HasProd (localFactor E s) (E.LSeries s)) := by
  intro _localFactor _IsLFunction _pointRank E hE s hs
  exact SeriesStep.result E s hs
