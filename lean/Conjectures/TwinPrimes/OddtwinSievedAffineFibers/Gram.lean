import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.High
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final03

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Gram

variable {F : Type} [Field F]

theorem lcm_dvd {L A B y : F[X]} (hl : L ≠ 0) (hab : IsCoprime A B) :
    L*A*B ∣ y ↔ L*A ∣ y ∧ L*B ∣ y := by
  constructor
  · intro h
    exact ⟨(dvd_mul_right (L*A) B).trans h,by
      rw [mul_right_comm] at h
      exact (dvd_mul_right (L*B) A).trans h⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨t,ht⟩ := (dvd_mul_right L A).trans ha
    rw [ht,mul_dvd_mul_iff_left hl] at ha hb
    rw [ht,mul_assoc,mul_dvd_mul_iff_left hl]
    exact hab.mul_dvd ha hb

theorem crt {L A B x y : F[X]} (hab : IsCoprime A B) (hxy : L ∣ x-y) :
    ∃ b : F[X], L*A ∣ b-x ∧ L*B ∣ b-y := by
  obtain ⟨u,v,h⟩ := hab
  obtain ⟨t,ht⟩ := hxy
  refine ⟨v*B*x+u*A*y,⟨-u*t,?_⟩,⟨v*t,?_⟩⟩
  · linear_combination x*h - u*A*ht
  · linear_combination y*h + v*B*ht

theorem lift_congr {D M x y f : F[X]} (he : M ∣ x-y) :
    D*M ∣ D^2*x-f ↔ D*M ∣ D^2*y-f := by
  have h : D*M ∣ D^2*x-f-(D^2*y-f) := by
    rw [show D^2*x-f-(D^2*y-f) = D*(D*(x-y)) by ring]
    exact mul_dvd_mul_left D (dvd_mul_of_dvd_right he D)
  exact ⟨fun ha => (dvd_sub_right ha).mp h, fun hb => (dvd_sub_left hb).mp h⟩

variable [Fintype F]

def fiber (D f M : F[X]) : Finset (V F M.natDegree) :=
  univ.filter fun x => D*M ∣ D^2*x.val-f

lemma compatible_fibers {D L A B f b : F[X]} (hd : D ≠ 0) (hl : L ≠ 0)
    (hab : IsCoprime A B)
    {x y : F[X]} (hx : L*A ∣ b-x) (hy : L*B ∣ b-y) :
    D*(L*A*B) ∣ D^2*b-f ↔ D*(L*A) ∣ D^2*x-f ∧ D*(L*B) ∣ D^2*y-f := by
  rw [← mul_assoc D,← mul_assoc D, lcm_dvd (mul_ne_zero hd hl) hab,
    mul_assoc D,mul_assoc D L B,lift_congr hx,lift_congr hy]

theorem sum_glue {D L A B : F[X]} (hd : D.Monic) (hl : L.Monic)
    (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B) (f : F[X])
    (g : F[X] → F[X] → ℂ)
    (hg : ∀ x u v : F[X], L*A ∣ x-u → L*B ∣ x-v → g u v = g x x) :
    (∑ u ∈ fiber D f (L*A), ∑ v ∈ fiber D f (L*B),
      if L ∣ u.val-v.val then g u.val v.val else 0) =
    ∑ b ∈ fiber D f (L*A*B), g b.val b.val := by
  have hm := hl.mul ha
  have hn := hl.mul hb
  have hq := hm.mul hb
  rw [← sum_product',← sum_filter]
  symm
  let pair := fun b : V F (L*A*B).natDegree => (rep hm b.val,rep hn b.val)
  have hu (b : V F (L*A*B).natDegree) : L*A ∣ b.val-(pair b).1.val :=
    dvd_sub_comm.mp (rep_mod hm _)
  have hv (b : V F (L*A*B).natDegree) : L*B ∣ b.val-(pair b).2.val :=
    dvd_sub_comm.mp (rep_mod hn _)
  refine sum_bij (fun b _ => pair b) ?_ ?_ ?_ ?_
  · intro b h
    obtain ⟨h₁,h₂⟩ := (compatible_fibers hd.ne_zero hl.ne_zero hab
      (hu b) (hv b)).mp (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,
      mem_filter.mpr ⟨mem_univ _,h₂⟩⟩,?_⟩
    have hg₁ := (dvd_mul_right L A).trans (hu b)
    have hg₂ := (dvd_mul_right L B).trans (hv b)
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hg₂ hg₁
  · intro b _ c _ he
    apply eq_of_mod hq
    rw [lcm_dvd hl.ne_zero hab]
    have h₁ := hu b
    have h₂ := hv b
    rw [he] at h₁ h₂
    exact ⟨by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ (hu c),
      by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₂ (hv c)⟩
  · rintro ⟨u,v⟩ hp
    obtain ⟨hmem,hxy⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
    obtain ⟨x,hx,hy⟩ := crt hab hxy
    let b := rep hq x
    have hrep : L*A*B ∣ b.val-x := rep_mod _ _
    obtain ⟨hu',hv'⟩ := (lcm_dvd hl.ne_zero hab).mp hrep
    have hx' : L*A ∣ b.val-u.val := by
      simpa only [sub_add_sub_cancel] using dvd_add hu' hx
    have hy' : L*B ∣ b.val-v.val := by
      simpa only [sub_add_sub_cancel] using dvd_add hv' hy
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,(compatible_fibers hd.ne_zero hl.ne_zero hab
      hx' hy').mpr ⟨(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩⟩,?_⟩
    exact Prod.ext (eq_of_mod hm (by
      simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hm b.val) hx'))
      (eq_of_mod hn (by simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hn b.val) hy'))
  · intro b _
    exact (hg b.val _ _ (hu b) (hv b)).symm

theorem kl_congr {M : F[X]} (hm : M.Monic) (ψ : AddChar F ℂ) (h : F[X])
    {x y : F[X]} (he : M ∣ x-y) :
    polyKloostermanSum ψ M h (-x) = polyKloostermanSum ψ M h (-y) := by
  unfold polyKloostermanSum
  refine sum_congr rfl fun u _ => residueChar_eq_of_dvd_sub ψ hm ?_
  rw [add_sub_add_left_eq_sub,← sub_mul,neg_sub_neg]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end FruitG1Affine.Gram
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin

namespace FruitG1Affine.Gram

variable {F : Type} [Field F]

lemma divide_box {K x : F[X]} (hK : K ≠ 0) {k l : ℕ} (hx : x ∈ V F k)
    (hd : K ∣ x) (hk : k ≤ K.natDegree + l) :
    ∃ a : V F l, x = K*a.val := by
  obtain ⟨a,rfl⟩ := hd
  have ha : a ∈ V F l := by
    by_cases hh : a = 0
    · simp [hh]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hK hh),
      natDegree_mul hK hh] at hx
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hh]
    omega
  exact ⟨⟨a,ha⟩,rfl⟩

variable [Fintype F]

lemma first_coordinate {D N : F[X]} (hd : D.Monic) {m : ℕ} (f : V F m)
    (b : V F N.natDegree) (hb : b ∈ fiber D f.val N) :
    ∃ a : V F (m-D.natDegree), f.val = D*a.val := by
  have h : D ∣ D^2*b.val-f.val := (dvd_mul_right D N).trans (mem_filter.mp hb).2
  have hd' : D ∣ D^2*b.val := by rw [sq,mul_assoc]; exact dvd_mul_right _ _
  exact divide_box hd.ne_zero f.property ((dvd_sub_right hd').mp h) (by omega)

lemma second_coordinate {D N : F[X]} (hd : D.Monic) (hn : N.Monic)
    {m : ℕ} (hm : m ≤ (D*N).natDegree) (f : V F m) (b : V F N.natDegree)
    (hb : b ∈ fiber D f.val N) :
    ∃ x : V F D.natDegree, D^2*b.val-f.val = D*N*x.val := by
  let k := (D*N).natDegree + D.natDegree
  have hf : f.val ∈ V F k := by
    exact mem_degreeLT.mpr ((mem_degreeLT.mp f.property).trans_le (by
      exact_mod_cast hm.trans (Nat.le_add_right _ _)))
  have hb' : D^2*b.val ∈ V F k := by
    have h := Selberg.mul_mem (hd.pow 2) hn b
    have hk : (D^2*N).natDegree = k := by
      rw [(hd.pow 2).natDegree_mul hn,natDegree_pow]
      unfold k
      rw [hd.natDegree_mul hn]
      omega
    rwa [hk] at h
  exact divide_box (hd.mul hn).ne_zero ((V F k).sub_mem hb' hf) (mem_filter.mp hb).2 le_rfl

theorem fiber_card {D N : F[X]} (hd : D.Monic) (hn : N.Monic) {m : ℕ}
    (hm : m ≤ (D*N).natDegree) :
    (∑ f : V F m, (fiber D f.val N).card) ≤
      Fintype.card F ^ (max m ((D*N).natDegree / 2)) := by
  let S := (univ : Finset (V F m)).sigma fun f => fiber D f.val N
  have hmem (a : ↥S) : a.val.2 ∈ fiber D a.val.1.val N := (mem_sigma.mp a.property).2
  choose F₁ h₁ using fun a : ↥S => first_coordinate hd a.val.1 a.val.2 (hmem a)
  choose F₂ h₂ using fun a : ↥S => second_coordinate hd hn hm a.val.1 a.val.2 (hmem a)
  have hF (a b : ↥S) (he : F₁ a = F₁ b) : a.val.1 = b.val.1 := by
    apply Subtype.ext
    rw [h₁ a,h₁ b,he]
  have hS : S.card = ∑ f : V F m, (fiber D f.val N).card := by
    unfold S
    rw [card_sigma]
  rw [← hS,← Fintype.card_coe,hd.natDegree_mul hn]
  by_cases h : N.natDegree ≤ D.natDegree
  · have hi : Function.Injective (fun a : ↥S => (F₁ a,a.val.2)) := by
      rintro ⟨⟨f,x⟩,hf⟩ ⟨⟨g,y⟩,hg⟩ he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have hfg : f = g := hF _ _ he₁
      change x = y at he₂
      subst g y
      rfl
    apply (Fintype.card_le_of_injective _ hi).trans
    rw [Fintype.card_prod,card_V,card_V,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · have hi : Function.Injective (fun a : ↥S => (F₁ a,F₂ a)) := by
      intro a b he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have hfg := hF a b he₁
      have eq := h₂ a
      rw [he₂,hfg,← h₂ b,sub_left_inj] at eq
      have hxy : a.val.2 = b.val.2 :=
        Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hd.ne_zero) eq)
      apply Subtype.ext
      exact Sigma.ext hfg (heq_of_eq hxy)
    apply (Fintype.card_le_of_injective _ hi).trans
    rw [Fintype.card_prod,card_V,card_V,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end FruitG1Affine.Gram
end

section
open scoped Classical Polynomial ComplexConjugate
open Finset Polynomial OddTwin OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open FruitG1Affine.Selberg AffineHighRatio

noncomputable section
namespace FruitG1Affine.Gram

variable {F : Type} [Field F]

lemma shift_unit {L A B z x y : F[X]} (ha : A ≠ 0) (hb : B ≠ 0)
    (hab : IsCoprime A B) (h : Shift A B L z x y) : IsCoprime z (A*B) := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  obtain ⟨p,q,hp,hq,_⟩ := AffineHighRatio.forward ha hb hi hj he
  obtain ⟨u,v,huv⟩ := hab
  refine IsCoprime.mul_right ⟨v*x,u+v*p,?_⟩ ⟨-u*y,v+u*q,?_⟩
  · linear_combination huv + v*hp
  · linear_combination huv + u*hq

variable [Fintype F]

lemma sum_small_box {M : F[X]} (hm : M.Monic) {m : ℕ} (h : m ≤ M.natDegree) (z : F[X]) :
    (∑ f : V F m, if M ∣ z-f.val then (1:ℂ) else 0) =
      if z %ₘ M ∈ V F m then (1:ℂ) else 0 := by
  have eq (f : V F m) : M ∣ z-f.val ↔ z %ₘ M = f.val := by
    have hf : f.val.degree < M.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      exact (mem_degreeLT.mp f.property).trans_le (by exact_mod_cast h)
    constructor
    · intro hd
      rw [modByMonic_eq_of_dvd_sub hm hd,(modByMonic_eq_self_iff hm).mpr hf]
    · intro he
      rw [← he]
      exact dvd_sub_comm.mp (dvd_modByMonic_sub _ _)
  simp_rw [eq]
  by_cases hx : z %ₘ M ∈ V F m
  · let f : V F m := ⟨_,hx⟩
    rw [ite_eq_left hx,sum_eq_single_of_mem f (mem_univ _),ite_eq_left (show z %ₘ M = f.val from rfl)]
    exact fun g _ hne => ite_eq_right fun he => hne (Subtype.ext he.symm)
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun f _ => ite_eq_right ?_
    intro he
    apply hx
    rw [he]
    exact f.property

theorem short_orthogonal {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {D N : F[X]} (hd : D.Monic) (hn : N.Monic) {k m : ℕ}
    (hk : (D*N).natDegree = k+m) (g : F[X] → ℂ) :
    (∑ s : V F k, ∑ b : V F N.natDegree, e ψ N (b.val*(s.val*D)) * g b.val) =
      (Fintype.card F:ℂ)^k * ∑ f : V F m, ∑ b ∈ fiber D f.val N, g b.val := by
  simp only [fiber,sum_filter]
  rw [sum_comm,sum_comm (s := (univ : Finset (V F m))),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he (s : V F k) : e ψ N (b.val*(s.val*D)) =
      residueChar F ψ (D*N) ((D^2*b.val)*s.val) := by
    rw [e_monic ψ hn,show D^2*b.val*s.val = D*(b.val*(s.val*D)) by ring,char_scale ψ hd hn]
  simp_rw [he]
  rw [← sum_mul,sum_V_residueChar_mul_eq_ite (show k ≤ k+m by omega) hψ (hd.mul hn) hk,
    Nat.add_sub_cancel_left]
  have hu := sum_small_box (hd.mul hn) (show m ≤ (D*N).natDegree by omega) (D^2*b.val)
  have hw := congrArg (fun u : ℂ => u*g b.val) hu
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at hw
  rw [hw]
  split <;> simp

lemma conjugate_kl (ψ : AddChar F ℂ) {Q : F[X]} (hq : Q.Monic) (h b : F[X]) :
    kl ψ Q (-h) b = conj (polyKloostermanSum ψ Q h (-b)) := by
  rw [kl_monic ψ hq]
  unfold polyKloostermanSum
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [OddTwin.Char3ReflectionEngine.conj_residueChar]
  congr 1
  ring

def shifted (ψ : AddChar F ℂ) (h L A B s : F[X]) : ℂ :=
  ∑ z ∈ inversePairs A B L s, e ψ (L*A) (h*z.1) * e ψ (L*B) (-h*z.2)

theorem shifted_empty {A B : F[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hab : IsCoprime A B)
    {z : F[X]} (hc : ¬ IsCoprime z (A*B)) (ψ : AddChar F ℂ) (h L : F[X]) :
    shifted ψ h L A B z = 0 := by
  unfold shifted
  exact sum_eq_zero fun _ ht => False.elim (hc (shift_unit ha hb hab (mem_filter.mp ht).2))

theorem shift_sum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {D L A B : F[X]} (hd : D.Monic) (hl : L.Monic) (ha : A.Monic) (hb : B.Monic)
    {k m : ℕ} (hk : (D*(L*A*B)).natDegree = k+m) (h : F[X]) :
    (Fintype.card F:ℂ)^(L*A*B).natDegree *
      (∑ s : V F k, shifted ψ h L A B (s.val*D)) =
    (Fintype.card F:ℂ)^k * ∑ f : V F m,
      ∑ b ∈ fiber D f.val (L*A*B), polyKloostermanSum ψ (L*A) h (-b.val) *
        conj (polyKloostermanSum ψ (L*B) h (-b.val)) := by
  rw [mul_sum,← short_orthogonal hψ hd ((hl.mul ha).mul hb) hk (fun b =>
    polyKloostermanSum ψ (L*A) h (-b) * conj (polyKloostermanSum ψ (L*B) h (-b)))]
  refine sum_congr rfl fun s _ => ?_
  rw [shifted,inverse_fourier ψ hψ ha.ne_zero hb.ne_zero hl.ne_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [kl_monic ψ (hl.mul ha),conjugate_kl ψ (hl.mul hb)]

end FruitG1Affine.Gram
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg AffineHighRatio OddTwin.Char3ReflectionEngine

noncomputable section
namespace FruitG1Affine.Gram

variable {F : Type} [Field F]

lemma cancel_mul (z : F[X]) {u : F[X]} (hu : u ≠ 0) : u*z/u = z := by
  apply mul_left_cancel₀ hu
  exact EuclideanDomain.mul_div_cancel' hu (dvd_mul_right u z)

lemma reduce_divisor {D R s t : F[X]} (hd : D.Monic) (hr : R.Monic) (hs : s ≠ 0) :
    (s*D ∣ t ∧ IsCoprime (t/(s*D)) R) ↔ s ∣ t ∧ content (D*R) (t/s) = D := by
  constructor
  · rintro ⟨⟨w,rfl⟩,hc⟩
    rw [cancel_mul _ (mul_ne_zero hs hd.ne_zero)] at hc
    rw [mul_assoc,cancel_mul _ hs]
    exact ⟨dvd_mul_right _ _,content_eq hd hr hc⟩
  · rintro ⟨⟨z,rfl⟩,he⟩
    rw [cancel_mul _ hs] at he
    obtain ⟨_,hz,u,v,h⟩ := content_spec (hd.mul hr) z
    rw [he] at hz h
    obtain ⟨w,rfl⟩ := hz
    rw [← mul_assoc,cancel_mul _ (mul_ne_zero hs hd.ne_zero)]
    refine ⟨dvd_mul_right _ _,u,v,?_⟩
    apply mul_left_cancel₀ hd.ne_zero
    linear_combination -h

lemma divisor_iff {L s D t : F[X]} (hl : L.Monic) (hs : s ≠ 0)
    (hD : D ∈ monicDivisors L) :
    (s*D ∣ t ∧ IsCoprime (t/(s*D)) (L/D)) ↔ s ∣ t ∧ content L (t/s) = D := by
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
  have hd := ((mem_monicDivisors_iff hl.ne_zero).mp hD).1
  rw [reduce_divisor hd hr hs, he]

variable [Fintype F]

def fullSet (A B L s : F[X]) : Finset F[X] :=
  (unitReps (s*L)).filter fun x => s ∣ B-A*x

theorem ratio_partition {L s : F[X]} (hl : L.Monic) (hs : s ≠ 0)
    (A B : F[X]) (g : F[X] → ℂ) :
    (∑ D ∈ monicDivisors L, ∑ x ∈ ratioSet A B (L/D) (s*D), g x) =
      ∑ x ∈ fullSet A B L s, g x := by
  have eq (D : F[X]) (hD : D ∈ monicDivisors L) :
      ratioSet A B (L/D) (s*D) =
        (fullSet A B L s).filter (fun x => content L ((B-A*x)/s) = D) := by
    obtain ⟨_,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
    ext x
    simp only [ratioSet,fullSet,mem_filter,divisor_iff hl hs hD,
      mul_assoc s D (L/D),he,and_assoc]
  refine (sum_congr rfl (fun D hD =>
    congrArg (fun T => ∑ x ∈ T, g x) (eq D hD))).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem _ (content_spec hl ((B-A*x)/s)).1,ite_eq_left rfl]
  exact fun D _ hD => ite_eq_right (Ne.symm hD)

def phaseSum (ψ : AddChar F ℂ) (h L A B s : F[X]) : ℂ :=
  e ψ (s*L*A*B) (h*B^2+h*A^2) *
    ∑ x ∈ fullSet A B L s, e ψ (s*L) (-h*(x+polyModInv (s*L) x))

theorem sum_all_divisors {L A B s : F[X]} (hl : L.Monic) (ha : A ≠ 0)
    (hb : B ≠ 0) (hab : IsCoprime A B) (hs : s ≠ 0) (ψ : AddChar F ℂ) (h : F[X]) :
    (∑ D ∈ monicDivisors L, ∑ z ∈ inversePairs A B (L/D) (s*D),
      e ψ (L/D*A) (h*z.1) * e ψ (L/D*B) (-h*z.2)) =
      phaseSum ψ h L A B s := by
  rw [phaseSum,← ratio_partition hl hs, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have hd := ((mem_monicDivisors_iff hl.ne_zero).mp hD).1
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
  have hs' := mul_ne_zero hs hd.ne_zero
  rw [inverse_identity ψ ha hb hr.ne_zero hs' hab,ratio_single ψ hs' hr.ne_zero,
    mul_assoc s D (L/D),he]

end FruitG1Affine.Gram
end
end
