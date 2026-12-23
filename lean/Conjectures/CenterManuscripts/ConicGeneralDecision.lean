import Mathlib

private theorem conic0 : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); let B := fun a x y : V => a.1*x.1*y.1+a.2.1*x.2.1*y.2.1+a.2.2*x.2.2*y.2.2; let Q := fun a x : V => B a x x; let S := fun a : V => |a.1| + |a.2.1| + |a.2.2|; let R := fun a x z : V => (Q a z*x.1-2*B a x z*z.1,Q a z*x.2.1-2*B a x z*z.2.1,Q a z*x.2.2-2*B a x z*z.2.2); ∀ a x z : V, x ≠ 0 → Q a x = 0 → Q a z ≠ 0 → R a x z ≠ 0 ∧ Q a (R a x z) = 0 ∧ H (R a x z) ≤ 3*S a*H z^2*H x) := by
  classical
  intro V H B Q S R a x z hx hq hz
  have hd (w : V) : 0 ≤ H w := (abs_nonneg _).trans (le_max_left _ _)
  have bd (u v : V) : |B a u v| ≤ S a * H u * H v := by
    have e (t b c : ℤ) (hb : |b| ≤ H u) (hc : |c| ≤ H v) :
        |t*b*c| ≤ |t| * H u * H v := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hc
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hd _))
    unfold B S
    simp only [add_mul]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (e _ _ _ (le_max_left _ _) (le_max_left _ _))
        (e _ _ _ ?_ ?_))) (e _ _ _ ?_ ?_))
    all_goals unfold H; first | exact le_max_of_le_right (le_max_left _ _) | exact le_max_of_le_right (le_max_right _ _)
  have hB : B a (R a x z) z = -(Q a z)*(B a x z) := by
    dsimp [R,Q,B]; ring
  refine ⟨fun e => ?_,?_,?_⟩
  · have hh : B a x z = 0 := by
      rw [e] at hB
      exact (mul_eq_zero.mp (show -(Q a z)*B a x z = 0 by rw [← hB];simp [B])).resolve_left (neg_ne_zero.mpr hz)
    apply hx
    simp [R,hh,Prod.ext_iff,hz] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · have E : Q a (R a x z) = Q a z ^ 2 * Q a x := by
      dsimp [R,Q,B];ring
    rw [E,hq,mul_zero]
  · have e (u v : ℤ) (hu : |u| ≤ H x) (hv : |v| ≤ H z) :
        |Q a z*u - 2*B a x z*v| ≤ 3*S a*H z^2*H x := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
      have p := mul_le_mul (bd z z) hu (abs_nonneg _) ((abs_nonneg _).trans (bd z z))
      have q := mul_le_mul (bd x z) hv (abs_nonneg _) ((abs_nonneg _).trans (bd x z))
      unfold Q
      linarith only [p,q]
    have E (w : V) : |w.1| ≤ H w ∧ |w.2.1| ≤ H w ∧ |w.2.2| ≤ H w := by
      unfold H;omega
    exact max_le (e _ _ (E x).1 (E z).1) (max_le (e _ _ (E x).2.1 (E z).2.1)
      (e _ _ (E x).2.2 (E z).2.2))

private theorem conic4 : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); ∀ (x : V) (n : ℕ), 0 < n → ∃ (k : ℤ) (z : V), 0 < |k| ∧ |k| ≤ (n:ℤ)^3 ∧ H ((n:ℤ)*n^3*z.1-k*x.1,(n:ℤ)*n^3*z.2.1-k*x.2.1,(n:ℤ)*n^3*z.2.2-k*x.2.2) < (n:ℤ)^3) := by
  classical
  intro V H x n hn
  let m := (n:ℤ)^3
  have p : 0 < (n:ℤ) := by exact_mod_cast hn
  have h : 0 < m := by unfold m; positivity
  let I := Fin (n^3+1)
  let r := fun (i : I) (u : ℤ) => (i.val : ℤ)*u/m
  let cell := fun (i : I) (u : ℤ) =>
    (⟨(r i u % n).toNat,by
      have := Int.emod_lt_of_pos (r i u) p
      omega⟩ : Fin n)
  let f := fun i : I => (cell i x.1,cell i x.2.1,cell i x.2.2)
  have lt : Fintype.card (Fin n × Fin n × Fin n) < Fintype.card I := by
    simp only [I,Fintype.card_fin,Fintype.card_prod]
    rw [show n*(n*n) = n^3 by ring]; omega
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f lt
  let k := (i.val : ℤ)-j.val
  let q := fun u => r i u / n - r j u / n
  have bd (u : ℤ) (he : cell i u = cell j u) :
      |(n:ℤ)*n^3*q u - k*u| < m := by
    have hv := congrArg Fin.val he
    change (r i u % n).toNat = (r j u % n).toNat at hv
    have ev : r i u % n = r j u % n := by
      have hi := Int.emod_nonneg (r i u) p.ne'
      have hj := Int.emod_nonneg (r j u) p.ne'
      omega
    have step : (n:ℤ)*q u = r i u - r j u := by
      unfold q
      rw [mul_sub]
      linarith [Int.emod_add_mul_ediv (r i u) n,Int.emod_add_mul_ediv (r j u) n]
    have aux : (n:ℤ)*n^3*q u-k*u = (j.val:ℤ)*u % m - (i.val:ℤ)*u % m := by
      change (n:ℤ)*m*q u - ((i.val:ℤ)-j.val)*u = _
      rw [mul_right_comm,step]
      unfold r
      linarith only [Int.emod_add_mul_ediv ((i.val:ℤ)*u) m,Int.emod_add_mul_ediv ((j.val:ℤ)*u) m]
    rw [aux,abs_lt]
    have := Int.emod_nonneg ((i.val:ℤ)*u) h.ne'
    have := Int.emod_nonneg ((j.val:ℤ)*u) h.ne'
    have := Int.emod_lt_of_pos ((i.val:ℤ)*u) h
    have := Int.emod_lt_of_pos ((j.val:ℤ)*u) h
    omega
  have bound (z : I) : (z.val:ℤ) ≤ m := by
    unfold m
    exact_mod_cast (Nat.le_of_lt_succ z.isLt)
  have nef : i.val ≠ j.val := mt Fin.ext ne
  simp only [f,Prod.mk.injEq] at e
  refine ⟨k,(q x.1,q x.2.1,q x.2.2),abs_pos.mpr ?_,?_,?_⟩
  · unfold k;omega
  · change |k| ≤ m
    have := bound i
    have := bound j
    rw [abs_le]
    unfold k
    omega
  · exact max_lt (bd _ e.1) (max_lt (bd _ e.2.1) (bd _ e.2.2))

private theorem conic5 : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); let B := fun a x y : V => a.1*x.1*y.1+a.2.1*x.2.1*y.2.1+a.2.2*x.2.2*y.2.2; let Q := fun a x : V => B a x x; let S := fun a : V => |a.1| + |a.2.1| + |a.2.2|; ∀ a : V, (∃ x : V, x ≠ 0 ∧ Q a x = 0) → ∃ x : V, x ≠ 0 ∧ Q a x = 0 ∧ H x ≤ (3*S a+2)^3) := by
  classical
  intro V H B Q S a sol
  let R := fun x z : V => (Q a z*x.1-2*B a x z*z.1,
    Q a z*x.2.1-2*B a x z*z.2.1,Q a z*x.2.2-2*B a x z*z.2.2)
  have pos (w : V) : 0 ≤ H w := (abs_nonneg _).trans (le_max_left _ _)
  have hmin : ∃ k : ℕ, ∃ x : V, x ≠ 0 ∧ Q a x = 0 ∧ H x ≤ k := by
    obtain ⟨x,hx,ex⟩ := sol
    exact ⟨(H x).toNat,x,hx,ex,by omega⟩
  obtain ⟨x,hx,ex,bx⟩ := Nat.find_spec hmin
  have minimal (w : V) (hw : w ≠ 0) (ew : Q a w = 0) : H x ≤ H w := by
    have h : Nat.find hmin ≤ (H w).toNat :=
      Nat.find_min' hmin ⟨w,hw,ew,by omega⟩
    have := pos w
    omega
  refine ⟨x,hx,ex,?_⟩
  by_contra! large
  let n := (3*S a+2).toNat
  have sa : 0 ≤ S a := by unfold S;positivity
  have en : (n:ℤ) = 3*S a+2 := Int.toNat_of_nonneg (by omega)
  have pn : 1 < (n:ℤ) := by omega
  let m := (n:ℤ)^3
  let N := (n:ℤ)*m
  have pm : 0 < m := by unfold m;positivity
  have mn : m < N := lt_mul_of_one_lt_left pm pn
  have pmx : m < H x := by unfold m;rw [en];exact large
  have pN : 0 < N := by omega
  have px : 0 < H x := by omega
  obtain ⟨k,z,hk,km,small⟩ := conic4 x n (by omega)
  let y : V := (N*z.1-k*x.1,N*z.2.1-k*x.2.1,N*z.2.2-k*x.2.2)
  change H y < m at small
  have scale (c : ℤ) (w : V) : H (c*w.1,c*w.2.1,c*w.2.2) = |c| * H w := by
    simp only [H,abs_mul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg c),mul_max_of_nonneg _ _ (abs_nonneg c)]
  by_cases hy : y = 0
  · change (N*z.1-k*x.1,N*z.2.1-k*x.2.1,N*z.2.2-k*x.2.2) = (0,0,0) at hy
    simp only [Prod.mk.injEq,sub_eq_zero] at hy
    have eh : N*H z = |k| * H x := by
      have e := scale N z
      rw [abs_of_pos pN,hy.1,hy.2.1,hy.2.2,scale] at e
      exact e.symm
    have nz : z ≠ 0 := by
      intro e
      have hp := mul_pos hk px
      rw [← eh,e] at hp
      simp [H] at hp
    have ez : Q a z = 0 := by
      apply (mul_eq_zero.mp (show N^2 * Q a z = 0 from ?_)).resolve_left (by positivity)
      calc
        _ = Q a (N*z.1,N*z.2.1,N*z.2.2) := by dsimp [Q,B];ring
        _ = k^2 * Q a x := by rw [hy.1,hy.2.1,hy.2.2];dsimp [Q,B];ring
        _ = 0 := by rw [ex,mul_zero]
    have hlt := mul_lt_mul_of_pos_right ((show |k| ≤ m from km).trans_lt mn) px
    exact hlt.not_ge ((mul_le_mul_of_nonneg_left (minimal z nz ez) pN.le).trans_eq eh)
  by_cases ey : Q a y = 0
  · exact small.not_ge (pmx.le.trans (minimal y hy ey))
  obtain ⟨ny,_,bd⟩ := conic0 a x y hx ex ey
  change R x y ≠ 0 at ny
  change H (R x y) ≤ 3*S a * H y ^ 2 * H x at bd
  have refl : R x y = (N^2*(R x z).1,N^2*(R x z).2.1,N^2*(R x z).2.2) := by
    dsimp [R,y,Q,B] at ex ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
    · linear_combination (2*k*N*z.1-k^2*x.1)*ex
    · linear_combination (2*k*N*z.2.1-k^2*x.2.1)*ex
    · linear_combination (2*k*N*z.2.2-k^2*x.2.2)*ex
  have nz' : R x z ≠ 0 := by
    intro e
    apply ny
    rw [refl,e]
    simp
  have ez' : Q a (R x z) = 0 := by
    have e : Q a (R x z) = Q a z ^ 2 * Q a x := by dsimp [R,Q,B]; ring
    rw [e,ex,mul_zero]
  rw [refl,scale,abs_of_nonneg (sq_nonneg N)] at bd
  have ll : 3*S a * H y ^ 2 < N^2 := by
    unfold N
    rw [mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos y) small.le 2)
      (by omega : 0 ≤ 3*S a)) (mul_lt_mul_of_pos_right (by nlinarith) (by positivity))
  exact (mul_lt_mul_of_pos_right ll px).not_ge
    ((mul_le_mul_of_nonneg_left (minimal (R x z) nz' ez') (sq_nonneg N)).trans bd)

namespace SparseArithmetic
open Primrec
lemma toNatP : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (nat_div.comp Primrec.encode (const 2)) (const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    split <;> omega

lemma negP : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp Primrec.encode (const 2)))).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 0 else (2 * n / 2) + 1) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
    split <;> omega

lemma diffP : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  apply Primrec₂.encode_iff.mp
  refine (nat_add.comp (nat_mul.comp (const 2) (nat_sub.comp fst snd))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))).to₂.of_eq ?_
  intro a b
  cases he : (a : ℤ) - b with
  | ofNat n =>
    change (a : ℤ) - b = n at he
    change 2 * (a-b) + (2 * (b-a) - 1) = 2 * n
    omega
  | negSucc n =>
    change 2 * (a-b) + (2 * (b-a) - 1) = 2 * n + 1
    omega

lemma timesNat : Primrec₂ (fun z : ℤ => fun n : ℕ => z * n) := by
  refine (diffP.comp (nat_mul.comp (toNatP.comp fst) snd)
    (nat_mul.comp (negP.comp fst) snd)).to₂.of_eq ?_
  intro z n
  simp only [Nat.cast_mul, ← sub_mul]
  congr 1
  omega

lemma intProd : Primrec₂ (fun x y : ℤ => x * y) := by
  let pos := toNatP
  let neg := negP
  refine (diffP.comp
    (nat_add.comp (nat_mul.comp (pos.comp fst) (pos.comp snd))
      (nat_mul.comp (neg.comp fst) (neg.comp snd)))
    (nat_add.comp (nat_mul.comp (pos.comp fst) (neg.comp snd))
      (nat_mul.comp (neg.comp fst) (pos.comp snd)))).to₂.of_eq ?_
  intro x y
  push_cast
  have hx : (x.toNat : ℤ) - (-x).toNat = x := by omega
  have hy : (y.toNat : ℤ) - (-y).toNat = y := by omega
  linear_combination y * hx + ((x.toNat : ℤ) - (-x).toNat) * hy



lemma sumP : Primrec₂ (fun x y : ℤ => x+y) := by
  refine (diffP.comp
    (nat_add.comp (toNatP.comp fst) (toNatP.comp snd))
    (nat_add.comp (negP.comp fst) (negP.comp snd))).to₂.of_eq ?_
  intro x y
  omega

end SparseArithmetic

namespace ConicSearch
open Primrec SparseArithmetic
abbrev V := ℤ × ℤ × ℤ
def eval (a x : V) : ℤ := a.1*x.1*x.1+a.2.1*x.2.1*x.2.1+a.2.2*x.2.2*x.2.2
def size (a : V) := |a.1| + |a.2.1| + |a.2.2|
def radius (a : V) := (3*size a+2)^3

lemma evalP : Primrec₂ eval := by
  have t : Primrec₂ (fun x y : ℤ => x*y*y) :=
    (intProd.comp (intProd.comp fst snd) snd).to₂
  exact (sumP.comp (sumP.comp (t.comp (fst.comp fst) (fst.comp snd))
      (t.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))))
    (t.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd)))).to₂

lemma radP : Primrec radius := by
  have ap : Primrec (fun z : ℤ => |z|) := by
    apply (diffP.comp (nat_add.comp toNatP negP) (const 0)).of_eq
    intro z
    rw [abs_eq_max_neg]
    omega
  have sp : Primrec size := sumP.comp (sumP.comp (ap.comp fst) (ap.comp (fst.comp snd)))
    (ap.comp (snd.comp snd))
  have bp := sumP.comp (intProd.comp (const 3) sp) (const 2)
  apply (intProd.comp (intProd.comp bp bp) bp).of_eq
  intro a
  simp [radius,pow_succ]

def segment (k : ℤ) := (List.range (2*k.toNat+1)).map (fun j : ℕ => (j:ℤ)-k.toNat)
lemma segP : Primrec segment :=
  list_map (list_range.comp (succ.comp (nat_mul.comp (const 2) toNatP)))
    (diffP.comp snd (toNatP.comp fst)).to₂

lemma prodP {A B : Type} [Primcodable A] [Primcodable B] :
    Primrec₂ (@List.product A B) := by
  exact (list_flatMap fst (list_map (snd.comp fst) ((snd.comp fst).pair snd).to₂).to₂).to₂

def box (a : V) := let s := segment (radius a); s.product (s.product s)
lemma boxP : Primrec box := by
  have p := segP.comp radP
  exact prodP.comp p (prodP.comp p p)

lemma memSeg {k z : ℤ} (h : |z| ≤ k) : z ∈ segment k := by
  rw [abs_le] at h
  exact List.mem_map.mpr ⟨(z+k).toNat,List.mem_range.mpr (by omega),by omega⟩

def ok (x a : V) := x ≠ 0 ∧ eval a x = 0
lemma checkP : PrimrecRel ok :=
  ((Primrec.eq.comp fst (const (0 : V))).not.and
    (Primrec.eq.comp (evalP.comp snd fst) (const 0)))

def valid (a : V) := ∃ x : ℚ × ℚ × ℚ, x ≠ 0 ∧
  a.1*x.1^2+a.2.1*x.2.1^2+a.2.2*x.2.2^2 = (0:ℚ)

lemma clear (a : V) (h : valid a) : ∃ x : V, x ≠ 0 ∧ eval a x = 0 := by
  obtain ⟨⟨x,y,z⟩,ne,eq⟩ := h
  let u : ℤ := x.num*y.den*z.den
  let v : ℤ := y.num*x.den*z.den
  let w : ℤ := z.num*x.den*y.den
  let D := (x.den:ℚ)*y.den*z.den
  have hD : D ≠ 0 := by
    have := x.den_pos
    have := y.den_pos
    have := z.den_pos
    unfold D;positivity
  have cv (r : ℚ) : (r.num : ℚ) = r * r.den := by
    have hn := r.den_pos
    exact (div_eq_iff (by positivity : (r.den:ℚ) ≠ 0)).mp (Rat.num_div_den r)
  have cx : (u:ℚ) = D*x := by unfold u D;push_cast;rw [cv x];ring
  have cy : (v:ℚ) = D*y := by unfold v D;push_cast;rw [cv y];ring
  have cz : (w:ℚ) = D*z := by unfold w D;push_cast;rw [cv z];ring
  refine ⟨(u,v,w),?_,?_⟩
  · intro e
    change (u,v,w) = (0,0,0) at e
    simp only [Prod.mk.injEq] at e
    rw [e.1,Int.cast_zero] at cx
    rw [e.2.1,Int.cast_zero] at cy
    rw [e.2.2,Int.cast_zero] at cz
    apply ne
    exact Prod.ext ((mul_eq_zero.mp cx.symm).resolve_left hD)
      (Prod.ext ((mul_eq_zero.mp cy.symm).resolve_left hD) ((mul_eq_zero.mp cz.symm).resolve_left hD))
  · change a.1*x^2+a.2.1*y^2+a.2.2*z^2 = (0:ℚ) at eq
    have he : (a.1:ℚ)*u*u+a.2.1*v*v+a.2.2*w*w = 0 := by
      rw [cx,cy,cz]
      linear_combination D^2 * eq
    unfold eval
    dsimp
    exact_mod_cast he

lemma liftQ (a x : V) (h : ok x a) : valid a := by
  obtain ⟨⟨x,y,z⟩,ne,e⟩ : ∃ x, ok x a := ⟨x,h⟩
  refine ⟨(x,y,z),?_,?_⟩
  · intro he
    apply ne
    change ((x:ℚ),(y:ℚ),(z:ℚ)) = (0,0,0) at he
    change (x,y,z) = (0,0,0)
    simpa only [Prod.mk.injEq,Int.cast_eq_zero] using he
  · change (a.1:ℚ)*x^2+a.2.1*y^2+a.2.2*z^2=0
    unfold eval at e
    dsimp at e
    rw [sq,sq,sq,← mul_assoc,← mul_assoc,← mul_assoc]
    exact_mod_cast e
end ConicSearch
open ConicSearch
private theorem conic2 : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let sol := fun a : V => ∃ x : ℚ × ℚ × ℚ, x ≠ 0 ∧ a.1*x.1^2+a.2.1*x.2.1^2+a.2.2*x.2.2^2 = (0:ℚ); PrimrecPred sol) := by
  classical
  change PrimrecPred valid
  apply (checkP.exists_mem_list.comp boxP Primrec.id).of_eq
  intro a
  constructor
  · rintro ⟨x,_,h⟩
    exact liftQ a x h
  · intro h
    obtain ⟨x,hx,e,b⟩ := conic5 a (clear a h)
    change max |x.1| (max |x.2.1| |x.2.2|) ≤ radius a at b
    rw [max_le_iff,max_le_iff] at b
    exact ⟨x,List.mem_product.mpr ⟨memSeg b.1,
      List.mem_product.mpr ⟨memSeg b.2.1,memSeg b.2.2⟩⟩,hx,e⟩

namespace ConicPivot
open Primrec SparseArithmetic ConicSearch
abbrev Mat := V × V
abbrev W := ℚ × ℚ × ℚ
def A (p : Mat) := p.1.1
def B (p : Mat) := p.1.2.1
def C (p : Mat) := p.1.2.2
def D (p : Mat) := p.2.1
def E (p : Mat) := p.2.2.1
def F (p : Mat) := p.2.2.2
def det (p : Mat) := A p*B p*C p + 2*D p*E p*F p - A p*F p*F p - B p*E p*E p - C p*D p*D p
def minor (p : Mat) := A p*B p-D p*D p
def cross (p : Mat) := A p*F p-D p*E p
def val (p : Mat) (x : W) : ℚ := A p*x.1^2+B p*x.2.1^2+C p*x.2.2^2+
  2*D p*x.1*x.2.1+2*E p*x.1*x.2.2+2*F p*x.2.1*x.2.2
def Change (p q : Mat) :=
  det q = det p ∧ ∃ g : W ≃ₗ[ℚ] W, ∀ x, val q (g x) = val p x

lemma same (p : Mat) : Change p p := ⟨rfl,LinearEquiv.refl _ _,fun _ => rfl⟩
lemma chain {p q r : Mat} (u : Change p q) (v : Change q r) : Change p r := by
  obtain ⟨eq,g,hg⟩ := u
  obtain ⟨er,f,hf⟩ := v
  exact ⟨er.trans eq,g.trans f,fun x => (hf (g x)).trans (hg x)⟩

def xy (p : Mat) : Mat := ((B p,A p,C p),D p,F p,E p)
def xz (p : Mat) : Mat := ((C p,B p,A p),F p,E p,D p)
def yz (p : Mat) : Mat := ((A p,C p,B p),E p,D p,F p)
def addY (p : Mat) : Mat := ((A p+B p+2*D p,B p,C p),D p+B p,E p+F p,F p)
def addZ (p : Mat) : Mat := ((A p,B p+C p+2*F p,C p),D p+E p,E p,F p+C p)

lemma change_xy (p : Mat) : Change p (xy p) := by
  let g : W ≃ₗ[ℚ] W :=
    { toFun := fun x => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro c x; ext <;> simp }
  refine ⟨?_,g,?_⟩
  · dsimp [det,xy,A,B,C,D,E,F];ring
  · intro x
    change val (xy p) (x.2.1,x.1,x.2.2) = val p x
    dsimp [val,xy,A,B,C,D,E,F]
    try push_cast
    ring

lemma change_xz (p : Mat) : Change p (xz p) := by
  let g : W ≃ₗ[ℚ] W :=
    { toFun := fun x => (x.2.2,x.2.1,x.1)
      invFun := fun x => (x.2.2,x.2.1,x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro c x; ext <;> simp }
  refine ⟨?_,g,?_⟩
  · dsimp [det,xz,A,B,C,D,E,F];ring
  · intro x
    change val (xz p) (x.2.2,x.2.1,x.1) = val p x
    dsimp [val,xz,A,B,C,D,E,F]
    try push_cast
    ring

lemma change_yz (p : Mat) : Change p (yz p) := by
  let g : W ≃ₗ[ℚ] W :=
    { toFun := fun x => (x.1,x.2.2,x.2.1)
      invFun := fun x => (x.1,x.2.2,x.2.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro c x; ext <;> simp }
  refine ⟨?_,g,?_⟩
  · dsimp [det,yz,A,B,C,D,E,F];ring
  · intro x
    change val (yz p) (x.1,x.2.2,x.2.1) = val p x
    dsimp [val,yz,A,B,C,D,E,F]
    try push_cast
    ring

lemma change_addY (p : Mat) : Change p (addY p) := by
  let g : W ≃ₗ[ℚ] W :=
    { toFun := fun x => (x.1,x.2.1-x.1,x.2.2)
      invFun := fun x => (x.1,x.2.1+x.1,x.2.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring }
  refine ⟨?_,g,?_⟩
  · dsimp [det,addY,A,B,C,D,E,F];ring
  · intro x
    change val (addY p) (x.1,x.2.1-x.1,x.2.2) = val p x
    dsimp [val,addY,A,B,C,D,E,F]
    try push_cast
    ring

lemma change_addZ (p : Mat) : Change p (addZ p) := by
  let g : W ≃ₗ[ℚ] W :=
    { toFun := fun x => (x.1,x.2.1,x.2.2-x.2.1)
      invFun := fun x => (x.1,x.2.1,x.2.2+x.2.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring }
  refine ⟨?_,g,?_⟩
  · dsimp [det,addZ,A,B,C,D,E,F];ring
  · intro x
    change val (addZ p) (x.1,x.2.1,x.2.2-x.2.1) = val p x
    dsimp [val,addZ,A,B,C,D,E,F]
    try push_cast
    ring

def first (p : Mat) := if A p = 0 then
    if B p = 0 then if C p = 0 then addY p else xz p else xy p
  else p
def nextPivot (p : Mat) := if minor p = 0 then
    if minor (yz p) = 0 then addZ p else yz p
  else p
def piv (p : Mat) := nextPivot (first p)
def diag (p : Mat) : V := (minor p,1,A p*det p)

lemma first_ok (p : Mat) (h : det p ≠ 0) : Change p (first p) ∧ A (first p) ≠ 0 := by
  unfold first
  split
  · rename_i a
    split
    · rename_i b
      split
      · rename_i c
        refine ⟨change_addY p,?_⟩
        change A p+B p+2*D p ≠ 0
        simp [det,a,b,c] at h
        simp [a,b,h]
      · exact ⟨change_xz p,by assumption⟩
    · exact ⟨change_xy p,by assumption⟩
  · exact ⟨same p,by assumption⟩

lemma next_ok (p : Mat) (a : A p ≠ 0) (h : det p ≠ 0) :
    Change p (nextPivot p) ∧ A (nextPivot p) ≠ 0 ∧ minor (nextPivot p) ≠ 0 := by
  unfold nextPivot
  split
  · rename_i d
    split
    · rename_i e
      refine ⟨change_addZ p,a,?_⟩
      intro z
      have eq : minor (addZ p) = minor p + minor (yz p) + 2*cross p := by
        dsimp [minor,addZ,yz,cross,A,B,C,D,E,F];ring
      have c : cross p = 0 := by omega
      have r : A p * det p = minor p * minor (yz p) - cross p ^ 2 := by
        dsimp [minor,yz,cross,det,A,B,C,D,E,F];ring
      exact mul_ne_zero a h (by rw [r,d,c];ring)
    · exact ⟨change_yz p,a,by assumption⟩
  · exact ⟨same p,a,by assumption⟩

noncomputable def coord (p : Mat) : W →ₗ[ℚ] W where
  toFun x := (A p*x.1+D p*x.2.1+E p*x.2.2, minor p*x.2.1+cross p*x.2.2,x.2.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro c x; ext <;> simp <;> ring

lemma injCoord (p : Mat) (ha : A p ≠ 0) (hm : minor p ≠ 0) :
    Function.Injective (coord p) := by
  intro x y e
  have X := congrArg Prod.fst e
  have Y := congrArg (fun t : W => t.2.1) e
  have Z : x.2.2 = y.2.2 := by
    have eq := congrArg (fun t : W => t.2.2) e
    exact eq
  simp only [coord,LinearMap.coe_mk,AddHom.coe_mk,Z,add_left_inj] at X Y
  have b : x.2.1 = y.2.1 := mul_left_cancel₀ (by exact_mod_cast hm : (minor p:ℚ) ≠ 0) Y
  rw [b] at X
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast ha : (A p:ℚ) ≠ 0)
    (add_right_cancel X)) (Prod.ext b Z)

def qdiag (t : V) (u : W) := (t.1:ℚ)*u.1^2+t.2.1*u.2.1^2+t.2.2*u.2.2^2

lemma square (p : Mat) (x : W) :
    qdiag (diag p) (coord p x) = ((A p * minor p : ℤ):ℚ) * val p x := by
  simp only [qdiag,diag,coord,LinearMap.coe_mk,AddHom.coe_mk,minor,cross,det,val]
  push_cast
  ring

lemma good (p : Mat) (h : det p ≠ 0) :
    let t := diag (piv p)
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
    ∃ (g : W ≃ₗ[ℚ] W) (m : ℤ), m ≠ 0 ∧ ∀ x, qdiag t (g x) = (m : ℚ)*val p x := by
  obtain ⟨w,a⟩ := first_ok p h
  obtain ⟨z,b,d⟩ := next_ok (first p) a (by rw [w.1];exact h)
  obtain ⟨e,f,hf⟩ : Change p (piv p) := chain w z
  let g := LinearEquiv.ofInjectiveEndo (coord (piv p)) (injCoord _ b d)
  refine ⟨d,one_ne_zero,mul_ne_zero b (by rw [e];exact h),
    f.trans g,A (piv p)*minor (piv p),mul_ne_zero b d,?_⟩
  intro x
  exact (square (piv p) (f x)).trans (by rw [hf])

lemma subP : Primrec₂ (fun u v : ℤ => u - v) := by
  have neg : Primrec (fun z : ℤ => -z) := by
    apply (diffP.comp negP toNatP).of_eq
    intro z;omega
  exact (sumP.comp fst (neg.comp snd)).to₂.of_eq (fun _ _ => (sub_eq_add_neg _ _).symm)

lemma ap : Primrec A := fst.comp fst
lemma bp : Primrec B := fst.comp (snd.comp fst)
lemma cp : Primrec C := snd.comp (snd.comp fst)
lemma dp : Primrec D := fst.comp snd
lemma ep : Primrec E := fst.comp (snd.comp snd)
lemma fp : Primrec F := snd.comp (snd.comp snd)
lemma primDet : Primrec det :=
  subP.comp (subP.comp (subP.comp
    (sumP.comp (intProd.comp (intProd.comp ap bp) cp)
      (intProd.comp (intProd.comp (intProd.comp (const 2) dp) ep) fp))
    (intProd.comp (intProd.comp ap fp) fp))
    (intProd.comp (intProd.comp bp ep) ep))
    (intProd.comp (intProd.comp cp dp) dp)
lemma primMinor : Primrec minor :=
  subP.comp (intProd.comp ap bp) (intProd.comp dp dp)
lemma primFirst : Primrec first := by
  have g : Primrec addY :=
    ((sumP.comp (sumP.comp ap bp) (intProd.comp (const 2) dp)).pair (bp.pair cp)).pair
      ((sumP.comp dp bp).pair ((sumP.comp ep fp).pair fp))
  have h : Primrec xz := (cp.pair (bp.pair ap)).pair (fp.pair (ep.pair dp))
  have k : Primrec xy := (bp.pair (ap.pair cp)).pair (dp.pair (fp.pair ep))
  exact Primrec.ite (Primrec.eq.comp ap (const 0))
    (Primrec.ite (Primrec.eq.comp bp (const 0))
      (Primrec.ite (Primrec.eq.comp cp (const 0)) g h) k) Primrec.id
lemma primNext : Primrec nextPivot := by
  have g : Primrec addZ :=
    (ap.pair ((sumP.comp (sumP.comp bp cp) (intProd.comp (const 2) fp)).pair cp)).pair
      ((sumP.comp dp ep).pair (ep.pair (sumP.comp fp cp)))
  have h : Primrec yz := (ap.pair (cp.pair bp)).pair (ep.pair (dp.pair fp))
  exact Primrec.ite (Primrec.eq.comp primMinor (const 0))
    (Primrec.ite (Primrec.eq.comp (primMinor.comp h) (const 0)) g h) Primrec.id

lemma outputP : Primrec (fun p => diag (piv p)) :=
  (primMinor.pair ((const 1).pair (intProd.comp ap primDet))).comp (primNext.comp primFirst)

end ConicPivot
open ConicPivot
theorem Conjectures.CenterManuscripts.ConicGeneralDecision : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let W := ℚ × ℚ × ℚ; let D := fun p : V × V => p.1.1*p.1.2.1*p.1.2.2 + 2*p.2.1*p.2.2.1*p.2.2.2 - p.1.1*p.2.2.2*p.2.2.2 - p.1.2.1*p.2.2.1*p.2.2.1 - p.1.2.2*p.2.1*p.2.1; let Q := fun (p : V × V) (x : W) => p.1.1*x.1^2+p.1.2.1*x.2.1^2+p.1.2.2*x.2.2^2+2*p.2.1*x.1*x.2.1+2*p.2.2.1*x.1*x.2.2+2*p.2.2.2*x.2.1*x.2.2; ∃ F : V × V → V × Bool, Primrec F ∧ ∀ p : V × V, D p ≠ 0 → let t := (F p).1; t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ (∃ (g : W ≃ₗ[ℚ] W) (m : ℤ), m ≠ 0 ∧ ∀ x, t.1*(g x).1^2+t.2.1*(g x).2.1^2+t.2.2*(g x).2.2^2 = m*Q p x) ∧ ((F p).2 = true ↔ ∃ x : W, x ≠ 0 ∧ Q p x = 0)) := by
  classical
  intro V W D Q
  have hp : PrimrecPred ConicSearch.valid := conic2
  refine ⟨fun p => (diag (piv p),decide (ConicSearch.valid (diag (piv p)))),
    outputP.pair (hp.decide.comp outputP),?_⟩
  intro p h
  obtain ⟨a,b,c,g,m,hm,hg⟩ := good p h
  refine ⟨a,b,c,⟨g,m,hm,hg⟩,?_⟩
  change decide (ConicSearch.valid (diag (piv p))) = true ↔ _
  rw [decide_eq_true_eq]
  have ht (x : W) : qdiag (diag (piv p)) (g x) = 0 ↔ Q p x = 0 := by
    rw [hg,mul_eq_zero,or_iff_right (by exact_mod_cast hm : (m : ℚ) ≠ 0)]
    rfl
  constructor
  · rintro ⟨y,ny,hy⟩
    obtain ⟨x,rfl⟩ := g.surjective y
    exact ⟨x,fun e => ny (by rw [e,map_zero]),(ht x).mp hy⟩
  · rintro ⟨x,nx,hx⟩
    exact ⟨g x,fun e => nx (g.injective (e.trans (map_zero g).symm)),(ht x).mpr hx⟩
