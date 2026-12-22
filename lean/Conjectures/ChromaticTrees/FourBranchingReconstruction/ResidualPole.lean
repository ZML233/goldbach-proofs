import Conjectures.ChromaticTrees.FourBranchingReconstruction.Badge

noncomputable section
namespace Cross
open FourHub TwigTree FourBoughs Polynomial
variable {A B U D M O Z N : Multiset ℕ} {g k h s r : ℕ}

def lightPole (g k h : ℕ) (A B D : Multiset ℕ) : Prop :=
  (1-u0^g)*(u0^k-u0)*(u0^h-u0)*shifted 1 A +
    (-u0)*(1-u0^g)*(1-u0^k)*(u0^h-u0)*shifted 1 B +
    (u0^g-u0)*(u0^k-u0)*(1-u0^h)*shifted 1 D =
  u0^2*(1-u0^g)*(1-u0^k)*(1-u0^h)

lemma rail_one (n : ℕ) : eval (-u0) (rail n) = u0^n-u0 := by
  rw [rail,eval_add,eval_X,eval_C]; ring

lemma packet_one {L : Multiset ℕ} (a : good L) : eval (-u0) (packet L) = shifted 1 L := by
  simpa only [pow_one] using packet_shift 1 a

lemma three_prod (g k h : ℕ) :
    decay u0 {g,k,h} = (1-u0^g)*(1-u0^k)*(1-u0^h) := by
  simp [decay,mul_assoc]

lemma read_pole
    (x : Same ⟨false,A,B,U,D,g,k,h⟩ ⟨true,M,O,Z,N,s,1,r⟩)
    (ha : A.card=2) (hb : B.card=1) (hc : U.card=2) (hd : D.card=2)
    (hm : M.card=2) (ho : O.card=0) (hz : Z.card=3) (hn : N.card=2) :
    lightPole g k h A B D := by
  have q := x.first_layer (n:=1)
    (by simp [Above,freeAll,ha,hb,hc,hd]) (by simp [Above,freeAll,hm,ho,hz,hn])
  have p := congrArg (decay u0) x.lengths.2
  simp only [gaps,three_prod] at p
  obtain ⟨_,_,_,_,_,_,a,b,_,d⟩ := x.left
  change good A at a
  change good B at b
  change good D at d
  have y := congrArg (eval (-u0)) q
  have op : O = 0 := Multiset.card_eq_zero.mp ho
  subst O
  simp only [layer,cardTerm,present,freeAll,ha,hb,hc,hd,hm,hz,hn,
    Multiset.card_zero, Bool.false_eq_true,ite_false, ite_true] at y
  norm_num only [eval_add,eval_mul,eval_X,Polynomial.eval_zero,ite_false,eval_pow,eval_port,rail_one,
    packet_one a,packet_one b,packet_one d,pow_one,sub_self,mul_zero,zero_mul,add_zero,zero_add,
    show packet 0 = 1 by simp [packet],Polynomial.eval_one] at y
  unfold lightPole
  linear_combination y - u0^2*p

lemma drop (i : ℕ) (h : 0 < i) :
    u0^i - u0 = -u0 * (1-u0^(i-1)) := by
  have z : u0 * u0^(i-1) = u0^i := by
    rw [← pow_succ',Nat.sub_add_cancel h]
  linear_combination -z

lemma reindex (i : ℕ) :
    shiftLeg 1 (i-1) = (1-u0^i) / (1-u0^(i-1)) ∨ i = 0 := by
  by_cases e : i = 0
  · exact .inr e
  left
  rw [shiftLeg,show 1+(i-1) = i by omega]

lemma shift_drop (i : ℕ) (h : 1 < i) :
    (1-u0^(i-1)) * shiftLeg 1 (i-1) = 1-u0^i := by
  rw [(reindex i).resolve_right (by omega),mul_div_cancel₀ _ (delta_ne (by omega))]

lemma no_middle (q : lightPole g 1 h A B D) (hg : 0 < g) (hh : 0 < h)
    (b : good B) (size : B.sum = 1+h-1) : False := by
  unfold lightPole at q
  rw [pow_one, sub_self,drop h hh] at q
  have a : (1-u0^(h-1))*shifted 1 B = 1-u0^h := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 u0_ne)
      (mul_ne_zero (delta_ne hg) (delta_ne (show 0 < 1 by decide))))
    rw [pow_one]
    linear_combination q
  have p : 1 < h := by
    by_contra! r
    rw [show h-1=0 by omega,pow_zero,sub_self,zero_mul] at a
    exact delta_ne hh a.symm
  have z : B = {h-1} := by
    apply shifted_inj b (by simp [good]; omega )
      (show 0 < 1 by decide)
    apply mul_left_cancel₀ (delta_ne (show 0 < h-1 by omega))
    rw [a]
    simpa [shifted,prodF] using (shift_drop h p).symm
  rw [z,Multiset.sum_singleton] at size
  omega

lemma no_left (q : lightPole 1 k h A B D) (pk : 1 < k) (ph : 0 < h)
    (a : good A) (b : good B) : False := by
  unfold lightPole at q
  have hk : 0 < k := by omega
  rw [pow_one,sub_self,drop k hk,drop h ph] at q
  have e : (1-u0^(k-1))*(1-u0^(h-1))*shifted 1 A +
      (1-u0^k)*(1-u0^(h-1))*shifted 1 B = (1-u0^k)*(1-u0^h) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 u0_ne)
      (delta_ne (show 0 < 1 by decide)))
    rw [pow_one]
    linear_combination q
  have hh : 1 < h := by
    by_contra! le
    rw [show h-1=0 by omega,pow_zero,sub_self,mul_zero,mul_zero,
      zero_mul,zero_mul,add_zero] at e
    exact mul_ne_zero (delta_ne hk) (delta_ne ph) e.symm
  have hh' := AtZero.delta (show 0 < h-1 by omega)
  have j := (((AtZero.delta (show 0 < k-1 by omega)).mul hh').mul (shifted_at 1 a)).add
    (((AtZero.delta hk).mul hh').mul (shifted_at 1 b))
  rw [e] at j
  have w := j.unique ((AtZero.delta hk).mul (AtZero.delta ph))
  norm_num at w

lemma right_pair (q : lightPole g k 1 A B D) (pg : 1 < g) (pk : 1 < k)
    (d : good D) : D = {g-1,k-1} := by
  unfold lightPole at q
  rw [pow_one,sub_self,drop g (by omega),drop k (by omega)] at q
  have e : (1-u0^(g-1))*(1-u0^(k-1))*shifted 1 D = (1-u0^g)*(1-u0^k) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 u0_ne)
      (delta_ne (show 0 < 1 by decide)))
    rw [pow_one]
    linear_combination q
  apply shifted_inj d (by intro i hi; simp at hi; omega) (show 0 < 1 by decide)
  apply mul_left_cancel₀ (mul_ne_zero (delta_ne (show 0 < g-1 by omega))
    (delta_ne (show 0 < k-1 by omega)))
  rw [e]
  simp only [shifted,prodF,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton]
  rw [mul_mul_mul_comm (1-u0^(g-1)),shift_drop g pg,shift_drop k pk]

end Cross
