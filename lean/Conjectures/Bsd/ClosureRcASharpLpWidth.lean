import Mathlib

/- Minimize the cost a + x²(b+1) at each location. One exchange
transfers the increment from x/2 to x to the second family at
distance x³/4. Summing on a common grid makes the shifted increments
telescope, with a small boundary contribution. -/
namespace WidthGrid
open Set Finset
abbrev Pt := ℝ × ℝ

def Box (A : Set Pt) (a b : ℝ) : Prop :=
  (∀ h ∈ A, 0 ≤ h.1 ∧ -1 ≤ h.2) ∧ ∃ h ∈ A, h.1 ≤ a ∧ h.2 ≤ b

def Trade (H L : ℝ → Set Pt) (K : ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Ioc u 2, ∀ h ∈ H u, ∀ l ∈ L v,
    ∃ h' ∈ H u, ∃ l' ∈ L v, ∃ t : ℝ, 0 ≤ t ∧
    h'.1 + l'.1 ≤ h.1 + l.1 + (v-u)*(1+t) ∧
    h'.2 ≤ l.2 + K * Real.log (8/(v-u)) ∧
    h'.2 ≤ h.2 - t + K * Real.log (8/(v-u)) ∧
    l'.2 ≤ l.2 + t + K * Real.log (8/(v-u))

noncomputable def fee (x : ℝ) (h : Pt) := h.1 + x^2*(h.2+1)
noncomputable def cost (A : Set Pt) (x : ℝ) := sInf (fee x '' A)

variable {A : Set Pt} {a b : ℝ}

lemma Box.ne (h : Box A a b) (x) : (fee x '' A).Nonempty := by
  obtain ⟨p,hp,_⟩ := h.2
  exact ⟨_,p,hp,rfl⟩

lemma Box.bdd (h : Box A a b) (x) : (0:ℝ) ∈ lowerBounds (fee x '' A) := by
  rintro _ ⟨p,hp,rfl⟩
  have u := h.1 p hp
  exact add_nonneg u.1 (mul_nonneg (sq_nonneg _) (by linarith [u.2]))

lemma Box.zero (h : Box A a b) (x) : 0 ≤ cost A x := le_csInf (h.ne x) (h.bdd x)

lemma Box.le (h : Box A a b) (x) {p} (hp : p ∈ A) : cost A x ≤ fee x p :=
  csInf_le ⟨0,h.bdd x⟩ (mem_image_of_mem _ hp)

lemma Box.minimize (h : Box A a b) (x : ℝ) {u : ℝ}
    (f : ∀ p ∈ A, u ≤ fee x p) : u ≤ cost A x := by
  apply le_csInf (h.ne x)
  rintro _ ⟨p,hp,rfl⟩
  exact f _ hp

lemma Box.cap (h : Box A a b) (x) : cost A x ≤ a + x^2*(b+1) := by
  obtain ⟨p,hp,w,r⟩ := h.2
  exact (h.le x hp).trans (add_le_add w (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)))

lemma Box.half (h : Box A a b) (x : ℝ) : cost A (x/2) ≤ cost A x := by
  apply h.minimize
  intro p hp
  apply (h.le _ hp).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) (by linarith [(h.1 p hp).2]))

lemma Box.witness (h : Box A a b) {x T : ℝ} (xp : 0 < x) (lt : cost A x < T) :
    ∃ p ∈ A, p.1 ≤ T ∧ p.2 ≤ T/x^2 := by
  by_contra! no
  apply (not_le.mpr lt)
  apply h.minimize
  intro p hp
  have q := h.1 p hp
  unfold fee
  by_cases u : p.1 ≤ T
  · have v := (div_lt_iff₀ (by positivity : 0 < x^2)).mp (no p hp u)
    nlinarith [sq_nonneg x]
  · exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith [q.2]))

end WidthGrid

namespace WidthGrid
open Set

variable {x K X : ℝ}

lemma estimate (xp : 0 < x) (xl : x ≤ 1/2) (k : 1 ≤ K) :
    x^2 * (K * Real.log (8/(x^3/4))) ≤ 6*x*K := by
  have e : 8/(x^3/4) = 2^5 * (1/x)^3 := by ring
  have r : Real.log (8/(x^3/4)) ≤ 6/x := by
    rw [e,Real.log_mul (by norm_num) (by positivity), Real.log_pow,Real.log_pow]
    push_cast
    have hl : (1:ℝ) ≤ 1/x := (le_div_iff₀ xp).mpr (by linarith)
    rw [show 6/x = 6*(1/x) by ring]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      Real.log_le_sub_one_of_pos (show 0 < 1/x by positivity)]
  calc
    _ ≤ x^2 * (K * (6/x)) := by gcongr
    _ = _ := by field_simp

lemma combine (xp : 0 < x) (xl : x ≤ 1/2) (k : 1 ≤ K)
    (h l i j : Pt) (jn : 0 ≤ j.1) (ln : -1 ≤ l.2)
    (t P : ℝ) (err : x^2 * P ≤ 6*x*K)
    (z : i.1 + j.1 ≤ h.1 + l.1 + x^3/4*(1+t))
    (m : i.2 ≤ l.2 + P) (a : i.2 ≤ h.2 - t + P) (b : j.2 ≤ l.2 + t + P) :
    fee x i + (1-x)*fee (x/2) j ≤ fee (x/2) h + fee x l + 14*x*K := by
  have f : 0 ≤ 1-x := by linarith
  have c : x^3/4 ≤ x*K := by
    have w : x^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left w xp.le]
  have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ 3*(x/2)^2 by positivity)
  have a' := mul_le_mul_of_nonneg_left a (sq_nonneg (x/2))
  have b' := mul_le_mul_of_nonneg_left b (mul_nonneg f (sq_nonneg (x/2)))
  have rem := mul_le_mul_of_nonneg_left err f
  have save := mul_nonneg (show 0 ≤ x^3 by positivity) (show 0 ≤ l.2+1 by linarith)
  have kp := mul_nonneg (sq_nonneg x) (show 0 ≤ K by linarith)
  have kp' := mul_nonneg xp.le (show 0 ≤ K by linarith)
  unfold fee
  linarith only [c,err,rem,z,m',a',b',save,kp,kp',mul_nonneg xp.le jn]

variable {D : ℝ} {H L : ℝ → Set Pt} {u v : ℝ}

lemma exchange (tr : Trade H L K) (k : 1 ≤ K) (y : 0 ≤ X)
    (a : Box (H u) 0 D) (b : Box (L v) X K)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Ioc u 2)
    (xp : 0 < x) (xl : x ≤ 1/2) (e : v-u = x^3/4) :
    cost (H u) x ≤ cost (H u) (x/2) + (cost (L v) x - cost (L v) (x/2)) + 16*x*(X+K) := by
  have cap : cost (L v) (x/2) ≤ X+K := by
    apply (b.cap _).trans
    have m : (x/2)^2 ≤ 1/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right m (show 0 ≤ K+1 by linarith)]
  have aux : cost (H u) x + (1-x)*cost (L v) (x/2) - 14*x*K - cost (L v) x ≤ cost (H u) (x/2) := by
    apply a.minimize
    intro h hh
    rw [sub_le_comm]
    apply b.minimize
    intro l hl
    obtain ⟨i,hi,j,hj,t,_,z,m,r,s⟩ := tr u hu v hv h hh l hl
    rw [e] at z m r s
    have f := combine xp xl k h l i j (b.1 j hj).1 (b.1 l hl).2 t _ (estimate xp xl k) z m r s
    linarith only [f,a.le x hi,mul_le_mul_of_nonneg_left (b.le (x/2) hj) (show 0 ≤ 1-x by linarith)]
  linarith only [aux,mul_le_mul_of_nonneg_left cap xp.le, mul_nonneg xp.le y,
    mul_nonneg xp.le (show 0 ≤ K by linarith)]
end WidthGrid

namespace WidthGrid
open Finset
variable {M J a : ℕ}

lemma shift (f : ℕ → ℝ) (s : a ≤ J) (h : ∀ i < M+J, 0 ≤ f i) :
    ∑ i ∈ range M, f (i+a) ≤ ∑ j ∈ range (M+J), f j := by
  let g := fun i : ℕ => i+a
  have sub : (range M).image g ⊆ range (M+J) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    dsimp [g]
    omega
  have z := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun i hi _ => h _ (mem_range.mp hi))
  rw [sum_image (show Set.InjOn g _ from fun _ _ _ _ e => Nat.add_right_cancel e)] at z
  exact z

noncomputable def total (A : ℝ → Set Pt) (N : ℕ) (h x : ℝ) :=
  ∑ i ∈ range N, cost (A (i*h)) x

variable {h x D K X : ℝ} {H L : ℝ → Set Pt}

lemma here (hp : 0 < h) (mh : M*h = 1) (i : ℕ) (hi : i < M) :
    (i:ℝ)*h ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hp.le).trans_eq mh⟩

lemma there (hp : 0 < h) (mh : M*h = 1) (jh : J*h ≤ 1) (i : ℕ) (hi : i < M+J) :
    (i:ℝ)*h ∈ Set.Icc (0:ℝ) 2 := by
  have t := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hi.le) hp.le
  push_cast at t
  exact ⟨by positivity,by linarith⟩

lemma mesh (tr : Trade H L K) (k : 1 ≤ K) (y : 0 ≤ X)
    (bh : ∀ u ∈ Set.Icc (0:ℝ) 1, Box (H u) 0 D)
    (bl : ∀ v ∈ Set.Icc (0:ℝ) 2, Box (L v) X K)
    (hp : 0 < h) (mh : M*h = 1) (jh : J*h ≤ 1)
    (xp : 0 < x) (xl : x ≤ 1/2) (am : a ≤ J) (eq : a*h = x^3/4) :
    total H M h x - total L (M+J) h x ≤
      total H M h (x/2) - total L (M+J) h (x/2) + M*(16*x*(X+K)) := by
  let f := fun i : ℕ => cost (L (i*h)) x - cost (L (i*h)) (x/2)
  have ns (i) (hi : i < M+J) : 0 ≤ f i :=
    sub_nonneg.mpr ((bl _ (there hp mh jh i hi)).half _)
  have est (i) (hi : i ∈ range M) :
      cost (H (i*h)) x ≤ cost (H (i*h)) (x/2) + f (i+a) + 16*x*(X+K) := by
    rw [mem_range] at hi
    have u := here hp mh i hi
    have v := there hp mh jh (i+a) (by omega)
    have e : ((i+a:ℕ):ℝ)*h - i*h = x^3/4 := by push_cast; linarith
    have r : (i:ℝ)*h < ((i+a:ℕ):ℝ)*h := by
      have p : 0 < x^3/4 := by positivity
      linarith
    exact exchange tr k y (bh _ u) (bl _ v) u ⟨r,v.2⟩ xp xl e
  have z := (sum_le_sum est)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at z
  have r := shift f am ns
  have e : ∑ i ∈ range (M+J), f i =
      total L (M+J) h x - total L (M+J) h (x/2) := by simp only [f,total,sum_sub_distrib]
  rw [e] at r
  unfold total at *
  linarith only [r,z]

lemma telescope (f : ℝ → ℝ) (b z : ℝ) (m : ℕ)
    (p : ∀ i < m, f (z/2^i) ≤ f ((z/2^i)/2) + b*(z/2^i)) :
    f z ≤ f (z/2^m) + 2*b*(z-z/2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have s := ih (fun i h => p i (by omega))
    have t := p m (by omega)
    rw [pow_succ,show z/(2^m*2)=z/2^m/2 by ring]
    linarith
end WidthGrid

namespace WidthGrid
open Finset
variable {h z D K X : ℝ} {H L : ℝ → Set Pt}

lemma tiny (D : ℝ) (p : 0 < z) (k : 1 ≤ K) :
    ∃ m : ℕ, (z/2^m)^2*(D+1) ≤ z*K := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  have t := (((hh.const_mul z).pow 2).mul_const (D+1))
  have lim : Filter.Tendsto (fun m : ℕ => (z/2^m)^2*(D+1)) Filter.atTop (nhds 0) := by
    simpa [div_pow,div_eq_mul_inv] using t
  exact (lim.eventually (ge_mem_nhds (show (0:ℝ)<z*K by positivity))).exists

lemma finish {M J m : ℕ} (tr : Trade H L K) (k : 1 ≤ K) (y : 0 ≤ X)
    (bh : ∀ u ∈ Set.Icc (0:ℝ) 1, Box (H u) 0 D)
    (bl : ∀ v ∈ Set.Icc (0:ℝ) 2, Box (L v) X K)
    (hp : 0 < h) (mh : M*h = 1) (jh : J*h ≤ 1)
    (extra : (J:ℝ) ≤ M*z) (zp : 0 < z) (zl : z ≤ 1/2)
    (last : (z/2^m)^2*(D+1) ≤ z*K)
    (move : ∀ i < m, ∃ a : ℕ, a ≤ J ∧ a*h = (z/2^i)^3/4) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ p ∈ H u, p.1 ≤ X+100*z*(X+K) ∧ p.2 ≤ (X+100*z*(X+K))/z^2 := by
  let f := fun x => total H M h x - total L (M+J) h x
  let b := (M:ℝ)*16*(X+K)
  have inc (i) (hi : i < m) : f (z/2^i) ≤ f (z/2^i/2) + b*(z/2^i) := by
    obtain ⟨a,am,eq⟩ := move i hi
    have xl : z/2^i ≤ 1/2 := by
      exact (div_le_self zp.le (one_le_pow₀ (by norm_num))).trans zl
    have e := mesh tr k y bh bl hp mh jh (by positivity) xl am eq
    unfold f b
    convert e using 2
    ring
  have tel := telescope f b z m inc
  have sm : total H M h (z/2^m) ≤ M*(z*K) := by
    rw [← nsmul_eq_mul,← card_range M,← sum_const,card_range,total]
    apply sum_le_sum
    intro i hi
    have v := (bh _ (here hp mh i (mem_range.mp hi))).cap (z/2^m)
    linarith
  have non : 0 ≤ total L (M+J) h (z/2^m) :=
    sum_nonneg fun i hi => (bl _ (there hp mh jh i (mem_range.mp hi))).zero _
  have ini : total L (M+J) h z ≤ (M:ℝ)*(X+2*z*K) + M*z*(X+K) := by
    calc
      _ ≤ ∑ _i ∈ range (M+J), (X+z^2*(K+1)) := by
        exact sum_le_sum fun i hi => (bl _ (there hp mh jh i (mem_range.mp hi))).cap _
      _ = (M:ℝ)*(X+z^2*(K+1)) + J*(X+z^2*(K+1)) := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,add_mul]
      _ ≤ _ := by
        have l : z^2*(K+1) ≤ 2*z*K := by
          have c : z^2 ≤ z := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ K by linarith)]
        have r : z^2*(K+1) ≤ K := by nlinarith
        gcongr
  have mp : 0 < (M:ℝ) := pos_of_mul_pos_left (show (0:ℝ)<M*h by linarith) hp.le
  have all : total H M h z < M*(X+100*z*(X+K)) := by
    unfold f b at tel
    have t : 0 < (M:ℝ)*z*K := by positivity
    have u : 0 ≤ (M:ℝ)*z*X := by positivity
    have rest : 0 ≤ 2*((M:ℝ)*16*(X+K))*(z/2^m) := by positivity
    linarith only [tel,ini,sm,non,t,u,rest]
  by_contra! no
  apply (not_le.mpr all)
  rw [← nsmul_eq_mul,← card_range M,← sum_const,card_range,total]
  apply sum_le_sum
  intro i hi
  have t := here hp mh i (mem_range.mp hi)
  by_contra! lt
  obtain ⟨p,hp,u,v⟩ := (bh _ t).witness zp lt
  exact (not_le.mpr (no _ t p hp u)) v

end WidthGrid

open WidthGrid in
theorem Conjectures.Bsd.ClosureRcASharpLpWidth : (by classical exact (∀ {z K X : ℝ} {H L : ℝ → Set (ℝ × ℝ)}, ((∃ D : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, (∀ h ∈ H u, 0 ≤ h.1 ∧ -1 ≤ h.2) ∧ ∃ h ∈ H u, h.1 ≤ 0 ∧ h.2 ≤ D) ∧ (∀ v ∈ Set.Icc (0 : ℝ) 2, (∀ l ∈ L v, 0 ≤ l.1 ∧ -1 ≤ l.2) ∧ ∃ l ∈ L v, l.1 ≤ X ∧ l.2 ≤ K) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Ioc u 2, ∀ h ∈ H u, ∀ l ∈ L v, ∃ h' ∈ H u, ∃ l' ∈ L v, ∃ t : ℝ, 0 ≤ t ∧ h'.1 + l'.1 ≤ h.1 + l.1 + (v - u) * (1 + t) ∧ h'.2 ≤ l.2 + K * Real.log (8 / (v - u)) ∧ h'.2 ≤ h.2 - t + K * Real.log (8 / (v - u)) ∧ l'.2 ≤ l.2 + t + K * Real.log (8 / (v - u)))) → 1 ≤ K → 0 ≤ X → ∀ n : ℕ, (2 : ℝ) ≤ n → z = 1 / n → ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ h ∈ H u, h.1 ≤ X + 100 * z * (X + K) ∧ h.2 ≤ (X + 100 * z * (X + K)) / z ^ 2)) := by
  intro z K X H L data k y n hn hz
  obtain ⟨⟨D,bh⟩,bl,tr⟩ := data
  have np : 0 < (n:ℝ) := by linarith
  have zp : 0 < z := hz.symm ▸ (show 0 < 1/(n:ℝ) by positivity)
  have zl : z ≤ 1/2 := by rw [hz];gcongr
  obtain ⟨m,hm⟩ := tiny D zp k
  let J := 8^m
  let M : ℕ := 4*n^3*J
  let h := z^3 / 4 / J
  have jp : 0 < (J:ℝ) := by dsimp [J];positivity
  have hp : 0 < h := by dsimp [h];positivity
  have mh : (M:ℝ)*h = 1 := by
    unfold M h
    push_cast
    rw [hz]
    field_simp
  have jh : (J:ℝ)*h = z^3 / 4 := by unfold h; field_simp
  have small : z^3/4 ≤ z := by
    have l := pow_le_pow_left₀ zp.le (show z ≤ 1 by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right l zp.le]
  have extra : (J:ℝ) ≤ (M:ℝ)*z := by
    rw [← mul_le_mul_iff_left₀ hp, jh, mul_right_comm,mh,one_mul]
    exact small
  refine finish (m:=m) tr k y bh bl hp mh (jh.le.trans (small.trans (by linarith))) extra zp zl hm ?_
  intro i im
  refine ⟨8^(m-i), Nat.pow_le_pow_right (by decide) (Nat.sub_le m i),?_⟩
  have t : (8:ℝ)^m = 8^(m-i)*8^i := by rw [← pow_add,Nat.sub_add_cancel im.le]
  have u : (8:ℝ)^i = ((2:ℝ)^i)^3 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  unfold h J
  push_cast
  rw [t,u]
  field_simp
