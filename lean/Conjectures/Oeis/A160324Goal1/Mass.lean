import Conjectures.Oeis.A240088.Primes
import Conjectures.Oeis.A160324Goal1.Rotations

-- SPDX-License-Identifier: Apache-2.0

section
/-! Supply of points from the split primes, and their distribution among
congruence classes. We use the quaternion transport of A240088 without
imposing the final positive-coordinate condition. -/

namespace Polygonal456
open Polygonal345 Hamilton Plane Quaternion PrimeSum

variable {p n : ℕ}

lemma orient {W : H} (hr : W.re = 0) (hw : normSq W = 2 * (6 * (n:ℤ) + 1)) :
    ∃ g : H, ∃ v : V, Hamilton.Small (normSq g) ∧ Point n v ∧ g * W = embed v * g := by
  obtain ⟨g,a,b,c,hg,h₁,hs,hc⟩ := permute hr hw
  obtain ⟨f,z,hf,hz,h₂⟩ := signed_sol hs hc
  refine ⟨f*g,z,?_,hz,?_⟩
  · rw [map_mul,hf,one_mul]
    rcases hg with h|h <;> rw [h] <;> unfold Hamilton.Small <;> decide
  · rw [mul_assoc,h₁,← mul_assoc f,h₂,mul_assoc]

lemma seed (n : ℕ) (hn : Squarefree (6*n+1)) :
    ∃ v : H, v.re = 0 ∧ normSq v = 2 * (6 * (n:ℤ)+1) ∧ Squarefree (normSq v) := by
  obtain ⟨x,b,y,hq⟩ := q_seed n
  have he : normSq (embed ⟨x,b,y⟩) = 2 * (6 * (n:ℤ)+1) := by rw [embed_norm,hq]
  exact ⟨_,embed_real _,he,he.symm ▸ Frame.squarefree_twice hn⟩

lemma point_for_root {v : H} (hv : v.re = 0)
    (hm : normSq v = 2 * (6 * (n:ℤ)+1)) (hp : p.Prime) (hl : 4 < p)
    {t : ℤ} (ht : ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2 + 2 * (↑(6*n+1:ℕ):ℤ)) :
    ∃ z : V, Point n z ∧ Carries v (embed z) p t := by
  have h := ht.2
  push_cast at h
  rw [← hm] at h
  obtain ⟨r,W,hr,hd,hw,hw',he⟩ :=
    move hp (hp.eq_two_or_odd'.resolve_left (by omega)) hv ht.1 h
  obtain ⟨g,z,hg,hz,hgz⟩ := orient hw (hw'.trans hm)
  exact ⟨z,hz,carries_of_move hr hd he hg hgz⟩

theorem many (hn : Squarefree (6*n+1)) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 24*(6*n+1) ∧
      IsSquare ((-2 * (↑(6*n+1:ℕ):ℤ) : ℤ) : ZMod p))
    (hu : ∀ p ∈ S, p^2 < 6*n+1) :
    ∃ f : (↥S × Bool) → V, (∀ i, Point n (f i)) ∧ Function.Injective f := by
  obtain ⟨v,hv,hm,hf⟩ := seed n hn
  have hp (p : ↥S) := hs p.val p.property
  have hl (p : ↥S) := split_big (hp p).1 (hp p).2.1
  choose t ht ht' using (fun p : ↥S => roots (hp p).1 (hp p).2.1 (hp p).2.2)
  choose f hF hC using (fun i : ↥S × Bool =>
    point_for_root hv hm (hp i.1).1 (hl i.1) (ht i.1 i.2))
  refine ⟨f,hF,?_⟩
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  have hu' (r : ↥S) : (r.val:ℤ)^2 < 6 * (n:ℤ)+1 := by exact_mod_cast hu _ r.property
  have hlt : 2*((p.val:ℤ)*q.val) < normSq v := by
    rw [hm]
    nlinarith only [hu' p,hu' q,sq_nonneg ((p.val:ℤ)-q.val)]
  have hcp : Carries v (embed (f (p,i))) p.val (t p i) := hC (p,i)
  have hcq : Carries v (embed (f (q,j))) q.val (t q j) := hC (q,j)
  rw [← he] at hcq
  obtain ⟨heq,he'⟩ := Carries.unique hv (embed_real _) hf (by omega)
    (hp p).1 (hp q).1 (hl p) hlt hcp hcq
  have heq' : p = q := Subtype.ext heq
  subst q
  rw [ht' p i j he']

open Finset Real

theorem supply (hn : Squarefree (6*n+1)) (hl : 600600000000 ≤ 6*n+1) :
    ∃ S : Finset ℕ, ∃ f : (↥S × Bool) → V, (∀ i, Point n (f i)) ∧ Function.Injective f ∧
      9/100 * scale (6*n+1) ≤ 2 * (S.card:ℝ) * log (top (scale (6*n+1))) := by
  classical
  let N := 6*n+1
  let S := primes N (scale N)
  have h (p : ℕ) (hp : p ∈ S) := (mem_filter.mp hp)
  obtain ⟨f,hf,hi⟩ := many hn S (fun p hp => (h p hp).2)
    (fun p hp => window_sq (h p hp).1 (h p hp).2.2.1)
  exact ⟨S,f,hf,hi,many_primes (Nat.odd_iff.mpr (by omega)) (scale_big hl) (scale_sq N).le⟩

variable {ι α : Type*} [Fintype ι]

omit [Fintype ι] in
lemma fixed_congruence (s : Finset (ι × ι)) (f : ι → V) (hf : Function.Injective f)
    (hp : ∀ i, Point n (f i)) (hs : Squarefree (6*n+1)) {d : ℕ} (hpos : 0 < d)
    (hc : ∀ z ∈ s, z.1 ≠ z.2 ∧ (d:ℤ) ∣ 6*(n:ℤ)+1 - innerQ (f z.1) (f z.2))
    {D : ℕ} (hd : ∀ e : ℤ, 0 < e → e ≤ 2 * (6*(n:ℤ)+1) → e.natAbs.divisors.card ≤ D) :
    s.card * d ≤ 1728 * D^5 * (2*(6*n+1)) := by
  let val (z : ι × ι) := 6*(n:ℤ)+1 - innerQ (f z.1) (f z.2)
  let k (z : ι × ι) := (val z / d).toNat
  have H (z : ι × ι) (hz : z ∈ s) :
      0 < k z ∧ k z * d ≤ 2*(6*n+1) ∧ (k z:ℤ) * d = val z := by
    have h := Frame.inner_small (hp _) (hp _) (hf.ne (hc z hz).1)
    have he : val z / d * d = val z := Int.ediv_mul_cancel (hc z hz).2
    have hh : 0 < val z / d := pos_of_mul_pos_left (by rw [he]; exact h.2) (show (0:ℤ) ≤ d by omega)
    have he' : (k z:ℤ) * d = val z := by rwa [show (k z:ℤ) = val z / d from Int.toNat_of_nonneg hh.le]
    refine ⟨by unfold k; omega,?_,he'⟩
    suffices (k z:ℤ)*d ≤ 2*(6*(n:ℤ)+1) by exact_mod_cast this
    rw [he']; unfold val; omega
  have ht (z : ι × ι) (hz : z ∈ s) : k z ∈ Icc 1 (2*(6*n+1)/d) :=
    mem_Icc.mpr ⟨(H z hz).1,(Nat.le_div_iff_mul_le hpos).mpr (H z hz).2.1⟩
  have h₁ : s.card ≤ 1728 * D^5 * (Icc 1 (2*(6*n+1)/d)).card := by
    refine card_le_mul_card_image_of_maps_to ht _ fun j _ => ?_
    apply Frame.count_inner _ f hf hp hs (6*(n:ℤ)+1-j*d) _ hd
    intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    have hv := (H z hz).2.2
    rw [hj] at hv; unfold val at hv
    exact ⟨(hc z hz).1,by omega⟩
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h₁
  apply (Nat.mul_le_mul_right d h₁).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma collisions [DecidableEq α] (g : ι → α) (t : Finset α) (hg : ∀ i, g i ∈ t) :
    (Fintype.card ι)^2 ≤ t.card *
      (univ.filter fun z : ι × ι => g z.1 = g z.2).card := by
  classical
  let s := univ.filter fun z : ι × ι => g z.1 = g z.2
  have hh : (Set.MapsTo (fun z : ι × ι => g z.1) ↑s ↑t) := fun z _ => hg z.1
  have he : s.card = ∑ a ∈ t, (univ.filter fun i => g i = a).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hh]
    refine sum_congr rfl fun a _ => ?_
    rw [sq,← card_product]
    congr 1
    ext z
    simp only [s,mem_product,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩
  change _ ≤ t.card * s.card
  rw [he,← card_univ,card_eq_sum_card_fiberwise (f := g) (t := t) (fun i _ => hg i)]
  simpa only [Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := t) (f := fun a => (univ.filter fun i => g i = a).card))

theorem restrict_card (f : ι → V) (hf : Function.Injective f) (hp : ∀ i, Point n (f i))
    (hs : Squarefree (6*n+1)) {d : ℕ} (hpos : 0 < d) (g : ι → α) (t : Finset α)
    (hg : ∀ i, g i ∈ t) (hc : ∀ i j, g i = g j → (d:ℤ) ∣ 6*(n:ℤ)+1 - innerQ (f i) (f j))
    {D : ℕ} (hd : ∀ e : ℤ, 0 < e → e ≤ 2 * (6*(n:ℤ)+1) → e.natAbs.divisors.card ≤ D) :
    (Fintype.card ι)^2 * d ≤ t.card *
      (Fintype.card ι * d + 1728 * D^5 * (2*(6*n+1))) := by
  classical
  let s := univ.filter fun z : ι × ι => g z.1 = g z.2
  have hub : (s.filter fun z => z.1 = z.2).card ≤ Fintype.card ι := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro i hi j hj h
    exact Prod.ext h (((mem_filter.mp hi).2.symm.trans h).trans (mem_filter.mp hj).2)
  have hlo : (s.filter fun z => ¬z.1 = z.2).card * d ≤ 1728 * D^5 * (2*(6*n+1)) := by
    apply fixed_congruence _ f hf hp hs hpos _ hd
    intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact ⟨h',hc _ _ (mem_filter.mp h).2⟩
  apply (Nat.mul_le_mul_right d (collisions g t hg)).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  change s.card * d ≤ _
  rw [← card_filter_add_card_filter_not (s := s) (fun z => z.1 = z.2),add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right d hub) hlo

end Polygonal456
end

section
/-! Transport for arbitrary odd moduli. An integral left ideal containing
an odd integer is principal by centered division. To rule out a corner of
the rounding cube, first divide the odd integer by the shortest element. -/

namespace Polygonal456.Ideals
open Polygonal345 Hamilton Quaternion Plane

def Primitive (z : H) := ∀ a c : ℤ, Div a (c • z) → a ∣ c

variable {z y r w v : H} {a b u : ℤ} {m n : ℕ}

lemma Primitive.left (hy : Primitive (y*z)) : Primitive z := by
  intro d e h
  apply hy
  rw [← mul_smul_comm]
  exact h.left _

lemma Primitive.right (hy : Primitive (z*y)) : Primitive z := by
  intro d e h
  apply hy
  rw [← smul_mul_assoc]
  exact h.right _

lemma Primitive.star (hy : Primitive z) : Primitive (star z) := by
  rintro d e ⟨x,h⟩
  apply hy
  refine ⟨Star.star x,?_⟩
  simpa only [Quaternion.star_smul,star_star] using congrArg Star.star h

def coords (v : H) : V := ⟨v.imI,v.imJ,v.imK⟩

lemma trace_one (hv : v.re = 0) (hp : 0 < normSq v) (hs : Squarefree (normSq v)) :
    ∃ t : V, (coords v).dot t = 1 := by
  have he : Frame.eu (coords v) = normSq v := by
    simp only [coords,Frame.eu_eq,normSq_def',hv]
    ring
  obtain ⟨d,hd,x,t,hx,ht⟩ := Frame.primitive (he.symm ▸ hp)
  rw [← he,hx,Frame.eu_scale,sq] at hs
  have hh := hs (d:ℤ) (dvd_mul_right _ _)
  have hd' : d = 1 := by
    rw [Int.isUnit_iff] at hh
    omega
  refine ⟨t,?_⟩
  rw [hx,Frame.scalar,ht,hd']
  rfl

lemma primitive_shift (hv : v.re = 0) (hp : 0 < normSq v) (hs : Squarefree (normSq v))
    (t : ℤ) : Primitive (Quaternion.coe t + v) := by
  obtain ⟨l,hl⟩ := trace_one hv hp hs
  rintro d e ⟨x,h⟩
  refine ⟨(coords x).dot l,?_⟩
  have hh : V.scale e (coords v) = V.scale d (coords x) := by
    simpa only [coords,V.scale,V.mk.injEq,Quaternion.imI_smul,Quaternion.imJ_smul,
      Quaternion.imK_smul,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
      Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,smul_eq_mul,zero_add]
        using congrArg coords h
  rw [← Frame.scalar,← hh,Frame.scalar,hl,mul_one]

def In (m : ℕ) (a x : H) := Div (m:ℤ) (x*a)

lemma remainder_in (hx : In m z r) (hy : In m z y) (q : H) : In m z (y-q*r) := by
  unfold In
  rw [sub_mul,mul_assoc]
  exact hy.sub (hx.left _)

lemma divide (hr : normSq r = m) (hm : 0 < m) (h : Odd m ∨ ¬(m:ℤ) ∣ normSq y) :
    ∃ q : H, normSq (y-q*r) < normSq r := by
  have hm' : 0 < (m:ℤ) := by omega
  have hh : Odd m ∨ ¬(m:ℤ)^2 ∣ normSq (y*star r) := by
    rw [map_mul,normSq_star,hr,sq,mul_dvd_mul_iff_right hm'.ne']
    exact h
  let q := quot (y*star r) m
  have he : rem (y*star r) m = (y-q*r)*star r := by
    rw [sub_mul,mul_assoc q,self_mul_star,hr,mul_coe_eq_smul]
    exact eq_sub_of_add_eq (rem_add _ _)
  have hl := rem_small _ hm hh
  rw [he,map_mul,normSq_star,hr,sq] at hl
  exact ⟨q,hr.symm ▸ lt_of_mul_lt_mul_right hl hm'.le⟩

theorem principal (ho : Odd m) (z : H) :
    ∃ r : H, 0 < normSq r ∧ In m z r ∧ ∀ y : H, In m z y → ∃ q : H, y = q*r := by
  classical
  have hm : 0 < m := ho.pos
  let M := Quaternion.coe (m:ℤ)
  have hM : In m z M := ⟨z,coe_mul_eq_smul _ _⟩
  have hn : normSq M = (m:ℤ)^2 := normSq_coe _
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ r : H, In m z r ∧ normSq r = (d:ℤ) :=
    ⟨m^2,by positivity,M,hM,by rw [hn]; push_cast; rfl⟩
  obtain ⟨d,⟨hd,r,hr,he⟩,hmin⟩ := Nat.findX hex
  have aux (y : H) (h : In m z y) (ha : Odd d ∨ ¬(d:ℤ) ∣ normSq y) :
      ∃ q : H, y = q*r := by
    obtain ⟨q,hq⟩ := divide he hd ha
    refine ⟨q,?_⟩
    by_contra hne
    have hp := norm_pos (sub_ne_zero.mpr hne)
    rw [he] at hq
    exact hmin (normSq (y-q*r)).toNat (by omega)
      ⟨by omega,_,remainder_in hr h q,(Int.toNat_of_nonneg hp.le).symm⟩
  have hod : Odd d := by
    by_contra h
    have hdiv : ¬(d:ℤ) ∣ normSq M := by
      rw [hn,← Nat.cast_pow,Int.natCast_dvd_natCast]
      exact fun h₀ => h (Odd.of_dvd_nat (show Odd (m^2) from ho.pow) h₀)
    obtain ⟨q,hq⟩ := aux M hM (Or.inr hdiv)
    exact hdiv ⟨normSq q,by rw [hq,map_mul,he,mul_comm]⟩
  exact ⟨r,by rw [he];omega,hr,fun y hy => aux y hy (Or.inl hod)⟩

theorem multiplier (ho : Odd m) (hp : Primitive z) (hd : (m:ℤ) ∣ normSq z) :
    ∃ r : H, normSq r = m ∧ Primitive r ∧ Div (m:ℤ) (r*z) := by
  obtain ⟨r,hp',hr,all⟩ := principal ho z
  have hs : In m z (star z) := by
    obtain ⟨c,hc⟩ := hd
    unfold In
    rw [star_mul_self,hc]
    exact ⟨(c : H),(smul_coe _ _).symm⟩
  obtain ⟨y,hy⟩ := all _ hs
  have hs' : Primitive r := Primitive.left (y := y) (hy ▸ hp.star)
  obtain ⟨x,hx⟩ := all (Quaternion.coe (m:ℤ)) ⟨z,coe_mul_eq_smul _ _⟩
  have h₁ : (m:ℤ) ∣ normSq r := by
    apply hp
    rw [← coe_mul_eq_smul,← star_mul_self,mul_assoc]
    exact hr.left (star r)
  have h₂ : normSq r ∣ (m:ℤ) := by
    apply hs'.star
    refine ⟨x,?_⟩
    rw [← coe_mul_eq_smul,hx,mul_assoc,self_mul_star,mul_coe_eq_smul]
  exact ⟨r,le_antisymm (Int.le_of_dvd (by exact_mod_cast ho.pos) h₂)
    (Int.le_of_dvd hp' h₁),hs',hr⟩

end Polygonal456.Ideals
end

section
/-! Each odd modulus, square divisor and root of the remaining modulus
gives a point together with two integral conjugators. -/

namespace Polygonal456.Ideals
open Polygonal345 Hamilton Quaternion Plane

variable {z y r w v : H} {a b u : ℤ} {m n : ℕ}

lemma comm_two (z v : H) : Div 2 (z*v - v*z) := by
  refine ⟨vec (z.imJ*v.imK-z.imK*v.imJ) (z.imK*v.imI-z.imI*v.imK)
    (z.imI*v.imJ-z.imJ*v.imI),?_⟩
  apply Quaternion.ext <;>
    simp only [vec,Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
      re_mul,imI_mul,imJ_mul,imK_mul,Quaternion.re_smul,Quaternion.imI_smul,
      Quaternion.imJ_smul,Quaternion.imK_smul,smul_eq_mul] <;> ring

lemma same_last (he : r*v = w*r) (hr : normSq r = m) (ho : Odd m)
    (hv : v.imK % 2 = 0) : w.imK % 2 = 0 := by
  have h := (comm_two r v).right (star r)
  rw [he,← sub_mul,mul_assoc,self_mul_star,hr,mul_coe_eq_smul] at h
  have hc : IsCoprime (2:ℤ) m := by
    obtain ⟨c,rfl⟩ := ho
    exact ⟨-(c:ℤ),1,by push_cast;ring⟩
  obtain ⟨x,hx⟩ := h.cancel hc
  have hk : w.imK - v.imK = 2*x.imK := congrArg QuaternionAlgebra.imK hx
  omega

structure Seed (n : ℕ) (v : H) : Prop where
  real : v.re = 0
  last : v.imK % 2 = 0
  norm : normSq v = 2 * (6*(n:ℤ)+1)
  sf : Squarefree (normSq v)

lemma get_seed (hs : Squarefree (6*n+1)) : ∃ v : H, Seed n v := by
  obtain ⟨x,b,y,hq⟩ := q_seed n
  have he : normSq (embed ⟨x,b,y⟩) = 2 * (6*(n:ℤ)+1) := by rw [embed_norm,hq]
  exact ⟨embed ⟨x,b,y⟩,embed_real _,show (-2*b-2*y) % 2 = 0 by omega,he,
    he.symm ▸ Frame.squarefree_twice hs⟩

structure Sends (v : H) (m : ℕ) (t : ℤ) (w : V) (z : H) : Prop where
  norm : normSq z = m
  prim : Primitive z
  div : Div (m:ℤ) (z * (Quaternion.coe t + v))
  conj : z*v = embed w*z

lemma send (h : Seed n v) (ho : Odd m) {t : ℤ}
    (ht : (m:ℤ) ∣ t^2 + 2 * (6*(n:ℤ)+1)) :
    ∃ w : V, Point n w ∧ ∃ z : H, Sends v m t w z := by
  rw [← h.norm,← shift h.real] at ht
  have hp : 0 < normSq v := by rw [h.norm]; omega
  obtain ⟨r,hr,pr,hd⟩ := multiplier ho (primitive_shift h.real hp h.sf t) ht
  obtain ⟨W,hW,hN,he⟩ := conjugate (by exact_mod_cast ho.pos) h.real hr hd
  have hk := same_last he hr ho h.last
  have hw : W = vec W.imI W.imJ W.imK := by
    apply Quaternion.ext
    · exact hW
    all_goals rfl
  have hn := hN.trans h.norm
  conv_lhs at hn => rw [hw]
  rw [norm_vec] at hn
  obtain ⟨f,w,hf,hw',hg⟩ := signed_sol hn hk
  rw [← hw] at hg
  refine ⟨w,hw',f*r,by rw [map_mul,hr,hf,one_mul],?_,?_,?_⟩
  · apply Primitive.left (y := star f)
    rwa [← mul_assoc,star_mul_self,hf,Quaternion.coe_one,one_mul]
  · rw [mul_assoc]
    exact hd.left f
  · rw [mul_assoc,he,← mul_assoc f,hg,mul_assoc]

def enc (b : Bool) (d : ℕ) (z : H) : H :=
  if b then -((d:ℤ) • z) else (d:ℤ) • z

lemma enc_norm (b : Bool) (d : ℕ) (z : H) :
    normSq (enc b d z) = (d:ℤ)^2 * normSq z := by
  cases b <;> simp only [enc,Bool.false_eq_true,↓reduceIte,Quaternion.normSq_neg,normSq_smul]

lemma enc_conj {w : V} (he : z*v = embed w*z) (b : Bool) (d : ℕ) :
    enc b d z * v = embed w * enc b d z := by
  cases b <;> simp only [enc,Bool.false_eq_true,↓reduceIte,neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,he]

lemma enc_dvd {b : Bool} {d : ℕ} {a : ℤ} (hp : Primitive z) :
    Div a (enc b d z) ↔ a ∣ (d:ℤ) := by
  constructor
  · rintro ⟨y,hy⟩
    apply hp
    cases b
    · exact ⟨_,hy⟩
    · exact ⟨-y, by rw [smul_neg,← hy]; simp [enc]⟩
  · rintro ⟨c,hc⟩
    cases b
    · exact ⟨c • z, by simp [enc,hc,mul_smul]⟩
    · exact ⟨-(c • z),by simp [enc,hc,mul_smul]⟩

lemma enc_unique {w w' : V} {m' d d' : ℕ} {t t' : ℤ} {b b' : Bool}
    (hs : Sends v m t w z) (hs' : Sends v m' t' w' y)
    (ht : 0 ≤ t ∧ t < m) (ht' : 0 ≤ t' ∧ t' < m') (hd : 0 < d) (hd' : 0 < d')
    (he : enc b d z = enc b' d' y) : d = d' ∧ m = m' ∧ t = t' := by
  have eq : (d:ℤ) = d' := by
    have h (a : ℤ) : a ∣ (d:ℤ) ↔ a ∣ (d':ℤ) := by
      rw [← enc_dvd (b := b) hs.prim,he,enc_dvd hs'.prim]
    exact le_antisymm (Int.le_of_dvd (by omega) ((h d).mp (dvd_refl _)))
      (Int.le_of_dvd (by omega) ((h d').mpr (dvd_refl _)))
  have hd₀ : d = d' := by exact_mod_cast eq
  subst d'
  have hh := congrArg normSq he
  rw [enc_norm,enc_norm,hs.norm,hs'.norm] at hh
  have hm : m = m' := by exact_mod_cast mul_left_cancel₀ (show (d:ℤ)^2 ≠ 0 by positivity) hh
  subst m'
  have hh : Div (m:ℤ) (z * (Quaternion.coe t' + v)) := by
    obtain ⟨q,hq⟩ := hs'.div
    have hz : z = y ∨ z = -y := by
      have hd'' : (d:ℤ) ≠ 0 := by omega
      cases b <;> cases b' <;> simp only [enc,Bool.false_eq_true,↓reduceIte,neg_inj] at he
      · exact Or.inl ((smul_right_inj hd'').mp he)
      · exact Or.inr ((smul_right_inj hd'').mp (by rw [smul_neg,he]))
      · exact Or.inr ((smul_right_inj hd'').mp (by rw [smul_neg,← he,neg_neg]))
      · exact Or.inl ((smul_right_inj hd'').mp he)
    rcases hz with h|h
    · exact ⟨q,by rw [h,hq]⟩
    · exact ⟨-q,by rw [h,neg_mul,hq,smul_neg]⟩
  have h := hs.div.sub hh
  rw [← mul_sub,add_sub_add_right_eq_sub,← Quaternion.coe_sub,mul_coe_eq_smul] at h
  have ht₀ : (m:ℤ) ∣ t-t' := hs.prim _ _ h
  have he₀ : t-t' = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht₀ (by omega)
  exact ⟨rfl,rfl,by omega⟩

end Polygonal456.Ideals
end

section
/-! Coordinates on each fiber of the quaternion transport. -/

namespace Polygonal456.Ideals
open Polygonal345 Hamilton Quaternion Plane

variable {z y r v : H} {t : V} {a b c d : ℤ} {n : ℕ}

def X (r z : H) : ℤ := (star r*z).re
def Y (t : V) (r z : H) : ℤ := (coords (star r*z)).dot t

lemma central (hv : v.re = 0) (h : z*v=v*z) (ht : (coords v).dot t = 1) :
    z = Quaternion.coe z.re + ((coords z).dot t) • v := by
  have ha : z.imJ*v.imK = z.imK*v.imJ := by
    have h₁ : (z*v).imI = (v*z).imI := by rw [h]
    rw [imI_mul,imI_mul] at h₁
    linarith
  have hb : z.imK*v.imI = z.imI*v.imK := by
    have h₁ : (z*v).imJ = (v*z).imJ := by rw [h]
    rw [imJ_mul,imJ_mul] at h₁
    linarith
  have hc : z.imI*v.imJ = z.imJ*v.imI := by
    have h₁ : (z*v).imK = (v*z).imK := by rw [h]
    rw [imK_mul,imK_mul] at h₁
    linarith
  unfold coords V.dot at ht ⊢
  apply Quaternion.ext
  · simp [hv]
  · change z.imI = 0+(z.imI*t.x+z.imJ*t.b+z.imK*t.y)*v.imI
    linear_combination -z.imI*ht+t.b*hc-t.y*hb
  · change z.imJ = 0+(z.imI*t.x+z.imJ*t.b+z.imK*t.y)*v.imJ
    linear_combination -z.imJ*ht-t.x*hc+t.y*ha
  · change z.imK = 0+(z.imI*t.x+z.imJ*t.b+z.imK*t.y)*v.imK
    linear_combination -z.imK*ht+t.x*hb-t.b*ha

lemma pair_coords {w : V} (hv : v.re = 0) (ht : (coords v).dot t = 1)
    (hr : r*v = embed w*r) (hz : z*v = embed w*z) :
    star r*z = Quaternion.coe (X r z) + Y t r z • v :=
  central hv (mixed_commutes hv (embed_real w) hz hr) ht

lemma coord_norm (hv : v.re = 0)
    (h : star r*z = Quaternion.coe a + b • v) :
    a^2 + normSq v*b^2 = normSq r*normSq z := by
  have hs : (b • v).re = 0 := by rw [Quaternion.re_smul,hv,smul_zero]
  have he := congrArg normSq h
  rw [map_mul,normSq_star,shift hs,normSq_smul] at he
  linarith

lemma coord_gap (hy : star r*y = Quaternion.coe c + b • v)
    (hz : star r*z = Quaternion.coe a + b • v) (hne : z ≠ y)
    (hr : Primitive r) (hp : 0 < normSq r)
    (ho : normSq r % 2 = 1)
    (ha : a % 2 = 1) (hc : c % 2 = 1) :
    2*normSq r ≤ |a-c| := by
  have h : normSq r • (z-y) = (a-c) • r := by
    rw [← coe_mul_eq_smul,← self_mul_star, mul_assoc,mul_sub,hz,hy,add_sub_add_right_eq_sub,
      ← Quaternion.coe_sub,mul_coe_eq_smul]
  obtain ⟨e,he⟩ := hr (normSq r) (a-c) ⟨z-y,h.symm⟩
  have hev : 2 ∣ e := by
    have hm := congrArg (· % 2) he
    rw [Int.mul_emod (normSq r),ho,one_mul,Int.emod_emod] at hm
    omega
  have he₀ : e ≠ 0 := by
    intro he'
    rw [he',mul_zero] at he
    rw [he,zero_smul] at h
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hp.ne'))
  rw [he,abs_mul,abs_of_pos hp,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by rw [abs_eq_max_neg]; omega) hp.le

lemma parity_x (hv : v.re = 0) (hf : normSq v % 2 = 0) (ho : normSq r % 2 = 1)
    (hz : normSq z % 2 = 1) (h : star r*z = Quaternion.coe a + b • v) :
    a % 2 = 1 := by
  have hc := congrArg (· % 2) (coord_norm hv h)
  rw [Int.add_emod,Int.mul_emod,Int.mul_emod (normSq r),hf,ho,hz,zero_mul,Int.zero_emod,add_zero,
    Int.emod_emod] at hc
  have := sq_mod_two a
  omega

end Polygonal456.Ideals
end

section
/-! Counting rows of an ellipse. In each horizontal row the points
have separation at least two. -/

noncomputable section
namespace Polygonal456.Ellipse
open Real Finset intervalIntegral

def arc (x : ℝ) := √(1-x^2)

lemma quarter : ∫ x in (0:ℝ)..1, arc x = π/4 := by
  have hc : Continuous arc := by unfold arc; fun_prop
  have he := integral_comp_neg (a := (0:ℝ)) (b := 1) arc
  have hx (x) : arc (-x) = arc x := by simp [arc]
  simp only [hx,neg_zero] at he
  have hi := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)
  rw [← he,show (∫ x in (-1:ℝ)..1, arc x) = π/2 from integral_sqrt_one_sub_sq] at hi
  linarith

lemma bars {T : ℝ} (ht : 0 < T) :
    ∑ i ∈ range (⌊T⌋₊+1), arc (i/T) ≤ T * (π/4) + 1 := by
  let f := fun x : ℝ => arc (x/T)
  have h : AntitoneOn f (Set.Icc 0 (0+(⌊T⌋₊:ℝ))) := by
    intro x hx y _ hxy
    have h0 := hx.1
    unfold f arc
    gcongr
  have h₁ := h.sum_le_integral
  simp only [zero_add] at h₁
  have hc : Continuous f := by unfold f arc; fun_prop
  have h₂ : (∫ x in (0:ℝ)..(⌊T⌋₊:ℝ), f x) ≤ ∫ x in (0:ℝ)..T, f x :=
    integral_mono_interval le_rfl (by positivity) (Nat.floor_le ht.le)
      (Filter.Eventually.of_forall fun _ => sqrt_nonneg _) (hc.intervalIntegrable _ _)
  have h₃ := h₁.trans h₂
  unfold f at h₃
  rw [integral_comp_div arc ht.ne',zero_div,div_self ht.ne',quarter,smul_eq_mul] at h₃
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_div,show arc 0 = 1 by simp [arc]]
  exact add_le_add_left h₃ _

variable {α : Type*} {s : Finset α} {x : α → ℝ} {j : α → ℤ} {S T : ℝ}

lemma row (hs : 0 ≤ S) (hb : ∀ i ∈ s, |x i| ≤ S)
    (hd : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → 2 ≤ |x i-x l|) : (s.card:ℝ) ≤ S+1 := by
  let f (i : α) := (x i + S)/2
  have h (i) (hi : i ∈ s) : 0 ≤ f i ∧ f i ≤ S := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb i hi)
    unfold f
    constructor <;> linarith
  have hu : s.card ≤ (range (⌊S⌋₊+1)).card := by
    refine card_le_card_of_injOn (fun i => ⌊f i⌋₊) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (h i hi).2))
    intro i hi l hl he
    change ⌊f i⌋₊ = ⌊f l⌋₊ at he
    by_contra hn
    have h₁ := Nat.floor_le (h i hi).1
    have h₂ := Nat.floor_le (h l hl).1
    have h₃ := Nat.lt_floor_add_one (f i)
    have h₄ := Nat.lt_floor_add_one (f l)
    rw [he] at h₁ h₃
    apply (hd _ hi _ hl hn).not_gt
    apply abs_lt.mpr
    change (⌊f l⌋₊:ℝ) ≤ (x i+S)/2 at h₁
    change (⌊f l⌋₊:ℝ) ≤ (x l+S)/2 at h₂
    change (x i+S)/2 < (⌊f l⌋₊:ℝ)+1 at h₃
    change (x l+S)/2 < (⌊f l⌋₊:ℝ)+1 at h₄
    constructor <;> linarith
  rw [card_range] at hu
  exact le_trans (by exact_mod_cast hu : (s.card:ℝ) ≤ (⌊S⌋₊:ℝ)+1)
    (add_le_add_left (Nat.floor_le hs) _)

def tag (i : ℤ) : ℕ × Bool := (i.natAbs,decide (0 ≤ i))

lemma count (hs : 0 < S) (ht : 0 < T)
    (hb : ∀ i ∈ s, (x i/S)^2 + ((j i:ℝ)/T)^2 ≤ 1)
    (hd : ∀ i ∈ s, ∀ l ∈ s, j i = j l → i ≠ l → 2 ≤ |x i-x l|) :
    (s.card:ℝ) ≤ π/2*S*T + 2*(S+T+1) := by
  let D := range (⌊T⌋₊+1) ×ˢ (univ : Finset Bool)
  let f (i : α) := tag (j i)
  have hj (i : α) : ((j i:ℝ)/T)^2 = (((j i).natAbs:ℝ)/T)^2 := by
    rw [div_pow,div_pow]
    congr 1
    simp
  have hmap : Set.MapsTo f ↑s ↑D := by
    intro i hi
    have h := hb i hi
    rw [hj] at h
    have hh : ((j i).natAbs:ℝ)/T ≤ 1 := by nlinarith [sq_nonneg (x i/S)]
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((div_le_iff₀ ht).mp hh |>.trans_eq (one_mul _)))),mem_univ _⟩
  have hu (b : ℕ × Bool) : ((s.filter fun i => f i = b).card:ℝ) ≤ S * arc (b.1/T) + 1 := by
    refine row (x := x) (mul_nonneg hs.le (sqrt_nonneg _)) ?_ ?_
    · intro i hi
      obtain ⟨h0,rfl⟩ := mem_filter.mp hi
      have h := hb i h0
      rw [hj] at h
      rw [mul_comm,← div_le_iff₀ hs,← abs_of_pos hs,← abs_div]
      exact le_sqrt_of_sq_le (by rw [sq_abs]; unfold f tag; dsimp only; linarith)
    intro i hi l hl hn
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    have he := hi'.trans hl'.symm
    simp only [f,tag,Prod.mk.injEq,decide_eq_decide] at he
    exact hd _ hi _ hl (by omega) hn
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  refine le_trans (sum_le_sum fun b _ => hu b) ?_
  unfold D
  rw [sum_product]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one,mul_one]
  linarith only [mul_le_mul_of_nonneg_left (bars ht) hs.le,Nat.floor_le ht.le]

end Polygonal456.Ellipse
end
end

section
noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 Hamilton Quaternion Plane Real Finset

variable {ι : Type} {v r : H} {w : V} {n : ℕ}

lemma normal {x a j M B : ℝ} (ha : 0 < a) (hm : 0 < M) (hb : 0 < B)
    (h : x^2 + M*j^2 ≤ a*B) :
    (x/a/(√B/√a))^2+(j/(√a*√B/√M))^2 ≤ 1 := by
  rw [div_pow,div_pow,div_pow,div_pow,div_pow,mul_pow,
    sq_sqrt ha.le,sq_sqrt hm.le,sq_sqrt hb.le]
  field_simp
  linarith

def area (v : H) := π / (2 * √((normSq v:ℤ) : ℝ))

def Spans (v : H) (w : V) :=
  ∃ r : H, Primitive r ∧ 0 < normSq r ∧ normSq r % 2 = 1 ∧ r*v = embed w*r

lemma bound (h : Seed n v) (hw : Spans v w) :
    ∃ C : ℝ, ∀ (s : Finset ι) (f : ι → H) (B : ℝ), 1 ≤ B →
      (∀ i ∈ s, normSq (f i) % 2 = 1 ∧ ((normSq (f i):ℤ):ℝ) ≤ B ∧ f i*v = embed w*f i) →
      Set.InjOn f ↑s → (s.card:ℝ) ≤ area v * B + C*√B := by
  obtain ⟨r,hpr,hp,ho,hr⟩ := hw
  have hvp : 0 < normSq v := by rw [h.norm]; omega
  obtain ⟨t,ht⟩ := trace_one h.real hvp h.sf
  have he : normSq v % 2 = 0 := by rw [h.norm]; omega
  let a : ℝ := (normSq r:ℤ)
  let M : ℝ := (normSq v:ℤ)
  have ha : 0 < a := by unfold a; exact_mod_cast hp
  have hm : 0 < M := by unfold M; exact_mod_cast hvp
  refine ⟨2*(1/√a+√a/√M+1),?_⟩
  intro s f B hb hs hi
  let S := √B/√a
  let T := √a*√B/√M
  have hb' : 0 < B := by linarith
  have hst : S*T = B/√M := by
    unfold S T
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity : √a ≠ 0),
      mul_self_sqrt hb'.le]
  let x (i : ι) : ℝ := X r (f i) / a
  let j (i : ι) : ℤ := Y t r (f i)
  have hc (i) (h₀ : i ∈ s) := pair_coords h.real ht hr (hs _ h₀).2.2
  have hq (i) (h₀ : i ∈ s) : (x i/S)^2+((j i:ℝ)/T)^2 ≤ 1 := by
    apply normal ha hm hb'
    have heq : (X r (f i):ℝ)^2+M*(j i:ℝ)^2 = a*((normSq (f i):ℤ):ℝ) := by
      unfold M a j
      exact_mod_cast coord_norm h.real (hc _ h₀)
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hs _ h₀).2.1 ha.le
  have hx (i) (h₀ : i ∈ s) := parity_x h.real he ho (hs _ h₀).1 (hc _ h₀)
  have hd (i) (hi' : i ∈ s) (l) (hl : l ∈ s) (he : j i = j l) (hn : i ≠ l) :
      2 ≤ |x i-x l| := by
    have h₁ := hc i hi'
    unfold j at he
    rw [he] at h₁
    have hgap := coord_gap (hc l hl) h₁ (fun heq => hn (hi hi' hl heq))
      hpr hp ho (hx i hi') (hx l hl)
    unfold x
    rw [← sub_div,abs_div,abs_of_pos ha,le_div_iff₀ ha]
    unfold a
    exact_mod_cast hgap
  refine (Ellipse.count (S := S) (T := T) (by unfold S; positivity) (by unfold T; positivity)
    hq hd).trans ?_
  have hh : 1 ≤ √B := Real.one_le_sqrt.mpr hb
  rw [mul_assoc (π/2),hst]
  change π/2*(B/√M)+2*(S+T+1) ≤ π/(2*√M)*B + _
  unfold S T
  rw [show π/2*(B/√M)=π/(2*√M)*B by field_simp]
  simp only [div_eq_mul_inv]
  linarith only [hh]

lemma finite_points (n : ℕ) : Set.Finite {w : V | Point n w} := by
  let d : ℤ := 6*(n:ℤ)+1
  let F := Set.Icc (-d) d
  have hf : Set.Finite F := Set.finite_Icc ..
  apply ((hf.prod (hf.prod hf)).image fun q => V.mk q.1 q.2.1 q.2.2).subset
  intro w hw
  have h : Q w.x w.b w.y = d := (show Point n w from hw).1
  unfold Q at h
  have aux (x : ℤ) (hx : x^2 ≤ d) : x ∈ F := by
    exact ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
  refine ⟨(w.x,w.b,w.y),⟨aux _ ?_,aux _ ?_,aux _ ?_⟩,rfl⟩ <;>
    nlinarith [sq_nonneg w.x,sq_nonneg w.b,sq_nonneg w.y]

def points (n : ℕ) := (finite_points n).toFinset

lemma points_mem : w ∈ points n ↔ Point n w := Set.Finite.mem_toFinset _

def rate (n : ℕ) (v : H) := (points n).card * area v

theorem family (h : Seed n v) :
    ∃ C : ℝ, ∀ (s : Finset ι) (f : ι → H) (g : ι → V) (B : ℝ), 1 ≤ B →
      (∀ i ∈ s, Point n (g i) ∧ Spans v (g i) ∧ normSq (f i) % 2 = 1 ∧
        ((normSq (f i):ℤ):ℝ) ≤ B ∧ f i*v = embed (g i)*f i) →
      Set.InjOn f ↑s → (s.card:ℝ) ≤ rate n v * B + C*√B := by
  classical
  let A := (points n).filter (Spans v)
  choose! C hc using fun (w : V) (hw : Spans v w) => bound (ι := ι) h hw
  refine ⟨∑ w ∈ A, C w,?_⟩
  intro s f g B hB hs hi
  have hmap : Set.MapsTo g ↑s ↑A :=
    fun i h₀ => mem_filter.mpr ⟨points_mem.mpr (hs i h₀).1,(hs i h₀).2.1⟩
  have hu (w) (hw : w ∈ A) :
      ((s.filter fun i => g i = w).card:ℝ) ≤ area v*B+C w*√B := by
    refine hc w (mem_filter.mp hw).2 _ f B hB ?_ (hi.mono (filter_subset _ _))
    intro i hi'
    obtain ⟨hi₀,rfl⟩ := mem_filter.mp hi'
    exact (hs i hi₀).2.2
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,rate,← mul_assoc]
  have ha : 0 ≤ area v := by unfold area; positivity
  have hl : A.card ≤ (points n).card := card_le_card (filter_subset _ _)
  have hb : 0 ≤ B := by linarith
  gcongr

end Polygonal456.Ideals
end
end

section
/-! Pad the tilted weights to mass X by interpolation with constant weights. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {M : ℕ} {X : ℝ}

lemma pad_tilt {f : ℕ → ℝ} (hd : Antitone f) (hn : ∀ i, 0 ≤ f i) (hf : f 0 ≤ 1)
    (ha : tot M f ≤ X) (hw : tot M (fun i => ((i:ℝ)-1)*f i) ≤ X^2)
    (hx : 1 ≤ X) (hm : X < M) :
    ∃ S : Sample M X, ∀ i, i ≤ M → tilt X i * f i ≤ S.w i := by
  let w (i : ℕ) := tilt X i * f i
  have hx' := zero_lt_one.trans_le hx
  have h₁ (i : ℕ) : 0 ≤ w i := by
    refine mul_nonneg ?_ (hn i)
    unfold tilt
    have hh : -(1:ℝ) ≤ ((i:ℝ)-1)/X := (le_div_iff₀ hx').mpr (by linarith only [hx,show (0:ℝ) ≤ i from Nat.cast_nonneg i])
    linarith
  have h₂ (i : ℕ) (hi : i ≤ M) : w i ≤ 1 := by
    have hv : (i:ℝ)*f i ≤ tot M f := by
      have hv := sum_le_sum (s:=Ioc 0 i) (f:=fun _ => f i) (g:=f)
        (fun j hj => hd (mem_Ioc.mp hj).2)
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hv
      exact hv.trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hi) (fun j _ _ => hn j))
    unfold w tilt
    have hh : ((i:ℝ)-1)/X*f i ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one hx']
      linarith only [hv,ha,hn i]
    linarith only [hh,(hd (Nat.zero_le i)).trans hf]
  let U := tot M w
  have hs : U ≤ X := tilt_total hx' ha hw
  have hu : (0:ℝ) < M-U := sub_pos.mpr (hs.trans_lt hm)
  let d := ((M:ℝ)-X)/(M-U)
  have hd₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr hm.le) hu.le
  have hd₁ : d ≤ 1 := (div_le_one hu).mpr (sub_le_sub_left hs _)
  have h₀ := sub_nonneg.mpr hd₁
  let p (i : ℕ) := d*w i+(1-d)
  have hp (i : ℕ) : 0 ≤ p i := add_nonneg (mul_nonneg hd₀ (h₁ i)) h₀
  have hp' (i : ℕ) (hi : i ≤ M) : p i ≤ 1 := by
    unfold p
    linarith only [mul_le_of_le_one_right hd₀ (h₂ i hi)]
  have hU : d * U + M * (1-d) = X := by
    linarith only [div_mul_cancel₀ ((M:ℝ)-X) hu.ne']
  have htp : tot M p = X := by
    unfold tot p
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    exact hU
  refine ⟨⟨p,hp,hp',htp,?_⟩,?_⟩
  · intro g b c hb hc h
    have htot : tot M (fun i => p i*g i) =
        d * tot M (fun i => w i*g i) + (1-d)*tot M g := by
      simp only [tot,p,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    rw [htot]
    have ht : tot M (fun i => w i*g i) ≤ b*U + (2*b*X+18*c)/17 :=
      tilt_control hx' hd hn hf ha hw hb hc h
    apply (add_le_add (mul_le_mul_of_nonneg_left ht hd₀)
      (mul_le_mul_of_nonneg_left (abs_le.mp (h M)).2 h₀)).trans
    linarith only [congrArg (b*·) hU,mul_nonneg h₀ hc,mul_nonneg h₀ (mul_nonneg hb hx'.le)]
  · intro i hi
    change w i ≤ d*w i+(1-d)
    linarith only [mul_le_of_le_one_right h₀ (h₂ i hi)]

end Polygonal456.Sieve
end
end

section
/-! Count how many labels can occur in a moving spherical cap, and
compare with the number of pairs carrying equal labels. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Finset
open scoped RealInnerProductSpace Classical

variable {ι L : Type*} [DecidableEq L]

def together (s : Finset ι) (l : ι → L) :=
  (s ×ˢ s).filter fun p => l p.1 = l p.2

lemma point_bound (s : Finset ι) (l : ι → L) (t : ℝ) :
    (2*t)*s.card ≤ t^2*(s.image l).card + (together s l).card := by
  let f := fun i : L => (s.filter (fun x => l x = i)).card
  have h : ∀ x ∈ s, l x ∈ s.image l := fun _ hx => mem_image_of_mem _ hx
  have hl : (s.card:ℝ) = ∑ i ∈ s.image l, (f i:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))).symm
  have hr : ((together s l).card:ℝ) = ∑ i ∈ s.image l, (f i:ℝ)^2 := by
    calc
      _ = ∑ x ∈ s, (f (l x) : ℝ) := by
        rw [together,← sum_boole,sum_product]
        apply sum_congr rfl
        intro x _
        simp_rw [show ∀ z, l x = l z ↔ l z = l x from fun z => eq_comm]
        exact sum_boole _ _
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' h (fun i => (f i:ℝ))]
        simp only [f,sum_const,nsmul_eq_mul,sq]
  rw [hl,hr,show t^2*((s.image l).card:ℝ) = ∑ _ ∈ s.image l,t^2 by
    rw [sum_const,nsmul_eq_mul,mul_comm],← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (t-f i)]

def active (s : Finset ι) (u : ι → E) (a : ℝ) (x : E) :=
  s.filter fun i => x ∈ cap a (u i)

lemma hits (s : Finset ι) (u : ι → E) (a : ℝ) (x : E) :
    ((active s u a x).card:ℝ) = ∑ i ∈ s, (cap a (u i)).indicator (1 : E → ℝ) x := by
  simp only [Set.indicator, Pi.one_apply, sum_boole,active]

lemma both (s : Finset ι) (u : ι → E) (l : ι → L) (a : ℝ) (x : E) :
    ((together (active s u a x) l).card:ℝ) =
      ∑ i ∈ together s l, (cap a (u i.1) ∩ cap a (u i.2)).indicator (1 : E → ℝ) x := by
  simp only [Set.indicator, Pi.one_apply, sum_boole]
  have h : together (active s u a x) l = (together s l).filter
      (fun i => x ∈ cap a (u i.1) ∩ cap a (u i.2)) := by
    ext i
    simp only [together,active,mem_product,mem_filter,Set.mem_inter_iff]
    tauto
  rw [h]

structure Capacity (s : Finset ι) (u : ι → E) (l : ι → L) (a C : ℝ) : Prop where
  pos : 0 < C
  upper : ∃ g : E → ℝ, Integrable g volume ∧ (∫ x, g x) ≤ volume₁ * C ∧
    ∀ x : E, x ≠ 0 → (((active s u a x).image l).card:ℝ) ≤ g x

lemma Capacity.bound {s : Finset ι} {u : ι → E} {l : ι → L} {a C : ℝ}
    (h : Capacity s u l a C) (ha : 0 < a) (hu : a < 1) (hn : ∀ i ∈ s, ‖u i‖ = 1) :
    ((s.card:ℝ)*area a)^2 ≤ volume₁ * C * ∑ i ∈ together s l, meet a (u i.1) (u i.2) := by
  obtain ⟨hc,g,hg,hg',hup⟩ := h
  let t := (s.card:ℝ)*area a/(volume₁*C)
  let f (i : ι) := (cap a (u i)).indicator (1 : E → ℝ)
  let b (p : ι × ι) := (cap a (u p.1) ∩ cap a (u p.2)).indicator (1 : E → ℝ)
  have hf (i : ι) (_ : i ∈ s) : Integrable (f i) volume :=
    (integrableOn_const (finite ..).ne).integrable_indicator (measurable ..)
  have hb (p : ι × ι) (_ : p ∈ together s l) : Integrable (b p) volume :=
    (integrableOn_const (finite_part Set.inter_subset_left)).integrable_indicator
      ((measurable ..).inter (measurable ..))
  have h₁ := (integrable_finsetSum s hf).const_mul (2*t)
  have h₂ := (hg.const_mul (t^2)).add (integrable_finsetSum _ hb)
  have h₃ : (∫ x, (2*t)*(∑ i ∈ s,f i x)) ≤ ∫ x, (t^2)*g x + ∑ p ∈ together s l,b p x := by
    apply integral_mono_ae h₁ h₂
    filter_upwards [show ∀ᵐ x : E ∂volume, x ≠ 0 from by rw [ae_iff];simp] with x hx
    have hv := point_bound (active s u a x) l t
    rw [hits,both] at hv
    exact hv.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hup x hx) (sq_nonneg t)) _)
  rw [integral_const_mul,integral_finsetSum _ hf,integral_add (hg.const_mul _) (integrable_finsetSum _ hb),
    integral_const_mul,integral_finsetSum _ hb] at h₃
  have h₄ := h₃.trans (add_le_add_left (mul_le_mul_of_nonneg_left hg' (sq_nonneg t)) _)
  have hl : (∑ i ∈ s,∫ x,f i x) = (s.card:ℝ)*area a := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (integral_indicator_one (measurable ..)).trans
      (cap_area (hn i hi) ha hu.le)
  have hr : (∑ p ∈ together s l, ∫ x,b p x) = ∑ i ∈ together s l, meet a (u i.1) (u i.2) :=
    sum_congr rfl fun i _ => integral_indicator_one ((measurable ..).inter (measurable ..))
  rw [hl,hr] at h₄
  have hv := mul_pos vol_pos hc
  have ht : t * (volume₁ * C) = (s.card:ℝ)*area a := div_mul_cancel₀ _ hv.ne'
  rw [← ht] at h₄ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₄ hv.le]

end Polygonal456.Caps
end
end

section
namespace Polygonal456.Caps
open Finset
open scoped RealInnerProductSpace Classical

variable {ι : Type*} {s : Finset ι} {p : ι → ℕ} {A B a δ : ℝ}

lemma kernel_zero (ha : 0 < a) (hu : a < 1) : kernel a 0 = 1 := by
  have h : ‖pole 1‖ = 1 := norm_pole zero_le_one le_rfl
  have ht : ⟪axis,pole 1⟫ ≤ ⟪axis,axis⟫ := by
    rw [inner_pole,real_inner_self_eq_norm_sq,norm_axis,one_pow]
  have hh := le_antisymm (mono a rfl (h.trans norm_axis.symm) ht)
    (mono a rfl (norm_axis.trans h.symm) (by rw [inner_pole,real_inner_self_eq_norm_sq,norm_axis,one_pow]))
  rw [kernel,sub_zero,ite_eq_left zero_lt_one,hh,meet,Set.inter_self,cap_area norm_axis ha hu.le]
  exact div_self (area_pos hu).ne'

end Polygonal456.Caps
end

section
/-! The quantitative inequality for labels on the sphere. The two
inputs are an upper bound on the average number of labels visible
from a cap and a bound on weighted collisions. -/

noncomputable section
namespace Polygonal456.Caps
open Finset
open scoped RealInnerProductSpace

variable {ι L : Type*} [DecidableEq ι] [DecidableEq L]

def off (s : Finset ι) (l : ι → L) := together s l \ s.diag

lemma mem_off {s : Finset ι} {l : ι → L} {z : ι × ι} : z ∈ off s l ↔
    z.1 ∈ s ∧ z.2 ∈ s ∧ l z.1 = l z.2 ∧ z.1 ≠ z.2 := by
  simp only [off,mem_sdiff,together,mem_filter,mem_product,mem_diag]
  tauto

theorem packing {s : Finset ι} {u : ι → E} {l : ι → L} {a C δ A : ℝ}
    (h : Capacity s u l a C) (ha : 0 < a) (hu : a < 1) (hz : 1 < 2*a^2)
    (hδ : 0 < δ)
    (hn : ∀ i ∈ s, ‖u i‖ = 1) (p : ι × ι → ℕ)
    (hp : ∀ i ∈ off s l, 0 < p i ∧ ⟪u i.1,u i.2⟫ = 1-δ*p i)
    (hpair : (∑ i ∈ off s l,kernel a (δ*p i)) ≤ A) :
    (s.card:ℝ)^2*((1-a)/2) ≤ C * (s.card + A) := by
  have hsub : s.diag ⊆ together s l := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_diag.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj ▸ hi⟩, congrArg _ hj⟩
  let F (i : ι × ι) := meet a (u i.1) (u i.2)
  have hd : (∑ i ∈ s.diag,F i) = (s.card:ℝ)*area a := by
    rw [← diag_card s,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_diag.mp hi
    unfold F meet
    rw [← h₂,Set.inter_self]
    exact cap_area (hn _ h₁) ha hu.le
  have he : (∑ i ∈ off s l,F i) =
      area a * (∑ i ∈ off s l,kernel a (δ*p i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hl,hr,_⟩ := mem_off.mp hi
    exact meet_eq ha hz hu (hn _ hl) (hn _ hr) (hp _ hi).2 (by positivity)
  have h₀ := h.bound ha hu hn
  change _ ≤ _ * (∑ i ∈ together s l,F i) at h₀
  rw [← sum_sdiff hsub,hd,show together s l \ s.diag = off s l from rfl,he] at h₀
  have hv := mul_pos vol_pos (area_pos hu)
  apply le_of_mul_le_mul_left _ hv
  calc
    _ = ((s.card:ℝ)*area a)^2 := by unfold area;ring
    _ ≤ _ := h₀
    _ ≤ volume₁*C*(area a * A+s.card*area a) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hpair (area_pos hu).le) _)
        (mul_pos vol_pos h.pos).le
    _ = _ := by ring

end Polygonal456.Caps
end
end

section
/-! A first-moment bound for the discretized overlap kernel. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace

variable {a r s δ : ℝ}

def weightedPart (a s : ℝ) := ∫ x in cap (1-s) axis, moment a x

lemma weighted_belt (ha : a < 1) (hr : 0 ≤ r) (hs : s < 1) (h : r ≤ s) :
    volume₁*((s-r)/2)*(r*(area a * kernel a s)) ≤ weightedPart a s - weightedPart a r := by
  have hh : cap (1-r) axis ⊆ cap (1-s) axis := by
    intro x hx
    refine ⟨hx.1,(mul_le_mul_of_nonneg_right (by linarith : 1-s ≤ 1-r) (norm_nonneg x)).trans hx.2⟩
  have ht := measureReal_sdiff hh (measurable ..) (finite ..).ne
  rw [cap_area norm_axis (by linarith) (by linarith),
    cap_area norm_axis (by linarith) (by linarith)] at ht
  have he : volume₁*((s-r)/2) =
      volume.real (cap (1-s) axis \ cap (1-r) axis) := by rw [ht];ring
  unfold weightedPart
  rw [he,← setIntegral_sdiff (measurable ..) (moment_int a).integrableOn hh,
    ← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrableOn_const (finite_part sdiff_subset))
    (moment_int a).integrableOn ((measurable ..).diff (measurable ..))
  intro v hv
  have hn : v ≠ 0 := by
    rintro rfl
    exact hv.2 (by simp [cap])
  have hb : ⟪axis,unit v⟫ < 1-r :=
    lt_of_not_ge fun hx => hv.2 ⟨hv.1.1,(unit_inner hn).mp hx⟩
  have hm := mul_le_mul_of_nonneg_left (mass_lower ha (hr.trans h) hs hn hv.1) hr
  unfold moment
  linarith only [hm,mul_le_mul_of_nonneg_right hb.le (mass_pos a v)]

lemma sum_distance (ha : 0 < a) (hu : a < 1) (hδ : 0 < δ) (m : ℕ) (hm : δ*m < 1) :
    (∑ i ∈ range m, (i:ℝ) * kernel a (δ*(i+1))) ≤ ((1-a)/δ)^2 := by
  have aux (j : ℕ) (hj : δ*j < 1) :
      volume₁ / 2 * area a * (δ^2*(∑ i ∈ range j, (i:ℝ) * kernel a (δ*(i+1)))) ≤
      weightedPart a (δ*j) := by
    induction j with
    | zero =>
      simp only [range_zero,sum_empty,mul_zero]
      exact integral_nonneg (moment_nonneg a)
    | succ j ih =>
      rw [Nat.cast_succ] at hj ⊢
      have h := weighted_belt hu (by positivity : 0 ≤ δ*j) hj (by linarith)
      have hh := ih (by linarith)
      rw [sum_range_succ]
      linarith only [h,hh]
  have ht : weightedPart a (δ*m) ≤ (1-a)*area a^2 :=
    (setIntegral_le_integral (moment_int a)
      (Filter.Eventually.of_forall (moment_nonneg a))).trans (total_moment ha hu)
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm _ (δ^2)]
  apply le_of_mul_le_mul_left _ (show 0 < volume₁ / 2 * area a from mul_pos (half_pos vol_pos) (area_pos hu))
  apply ((aux m hm).trans ht).trans
  unfold area
  exact le_of_eq (by ring)

end Polygonal456.Caps
end
end

section
/-! Normalize the adjusted cap kernel to mass X. -/

noncomputable section
namespace Polygonal456.Caps
open Finset Sieve

variable {M : ℕ} {a δ X : ℝ}

lemma kernel_sample (ha : 0 < a) (hu : a < 1) (hδ : 0 < δ) (hm : δ*M < 1)
    (ht : (1-a)/δ < M) (hx : 1 ≤ X) (h : X = (1-a)/δ) :
    ∃ S : Sample M X, ∀ i : ℕ, i ≤ M → tilt X i * kernel a (δ*i) ≤ S.w i := by
  let f (i : ℕ) := kernel a (δ*i)
  have hd : Antitone f := fun i j hij => kernel_anti hu (by positivity : 0 ≤ δ*i)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hδ.le)
  have he (g : ℕ → ℝ) : tot M g = ∑ i ∈ range M,g (i+1) := by
    clear hm ht
    induction M with
    | zero => rw [tot_zero,range_zero,sum_empty]
    | succ M ih => rw [sum_range_succ,tot_succ,ih]
  refine pad_tilt hd (fun _ => kernel_nonneg hu _) (kernel_le_one ha hu _) ?_ ?_ hx (h.trans_lt ht)
  · rw [he,h,le_div_iff₀ hδ,mul_comm]
    simpa only [f,Nat.cast_add,Nat.cast_one] using sum_kernel ha hu hδ M hm
  · rw [he,h]
    simpa only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using sum_distance ha hu hδ M hm

end Polygonal456.Caps
end
end

section
/-! The local restriction at two for the inner products of two points.
After removal of all factors of two the small argument is in a pair
of odd residue classes modulo eight. -/

namespace Polygonal456.Frame
open Polygonal345 Plane Grid

variable {n k h d : ℕ} {v w u t : V}

lemma odd_sq (x : ℤ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
  have he : x = 2*(x/2)+1 := by omega
  have ho : (2:ℤ) ∣ x/2*(x/2+1) := by
    rcases show x/2 % 2 = 0 ∨ x/2 % 2 = 1 by omega with hh|hh
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  apply (show x^2 = 4*(x/2*(x/2+1))+1 from
    by linear_combination (x+2*(x/2)+1)*he) ▸ (by omega : (4*(x/2*(x/2+1))+1) % 8=1)

lemma local_equation {H B : ℤ} (hu : eu u = 2*H) (ht : eu t = B)
    (ho : u.dot t = 0) (hu₁ : u.x % 2=1) (hu₂ : u.b % 2=1) (hu₃ : u.y % 2=0) :
    ∃ y z a : ℤ, H % 4 = (1+2*(y % 2)) % 4 ∧
      H*z^2+2*a^2 = (H-2*y^2)*B := by
  have hy : u.y = 2*(u.y/2) := by omega
  have hm := resolution u t Pair.ey Pair.ey ho
  simp only [hu,ht,Pair.ey,V.dot,mul_one,mul_zero,zero_add,add_zero] at hm
  have he : (cross u t).y % 2=0 := by
    have hs := four_even (cross u t).y
    rw [← sq] at hm
    have hr : 2 ∣ B*u.y^2 := dvd_mul_of_dvd_right (dvd_pow (by omega) (by decide)) _
    have hw : 2 ∣ 2*H*t.y^2 := by exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    rw [← sq,← sq] at hm
    have hv : 2 ∣ 2*H*B := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    omega
  have ha : (cross u t).y = 2*((cross u t).y/2) := by omega
  refine ⟨u.y/2,t.y,(cross u t).y/2,?_,?_⟩
  · rw [eu_eq,hy] at hu
    have hg := odd_sq _ hu₁
    have hh := odd_sq _ hu₂
    have hj := four_even (u.y/2)
    rw [mul_pow] at hu
    omega
  · rw [hy,ha] at hm
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination hm

def localOK (H q b : ℤ) : Prop :=
  let a := if H % 4 = 1 then H else H-2
  (q*a) % 8 = (if b = 0 then H else 1) % 8 ∨
    (q*a) % 8 = (if b = 0 then H+2 else 1+2*H) % 8

lemma local_mod {H q b y z a : ℤ} (hb : b = 0 ∨ b = 1)
    (hh : H % 2=1) (hq : q % 2=1) (hy : H % 4 = (1+2*(y % 2)) % 4)
    (he : H*z^2+2*a^2 = (H-2*y^2)*((1+b)*q)) : localOK H q b := by
  let x := if H % 4 = 1 then H else H-2
  have hm : (H-2*y^2) % 8 = x % 8 := by
    have := four_even y
    dsimp only [x]
    split <;> omega
  rcases hb with rfl | rfl
  · have hw : z % 2=1 := by
      have h1 := congrArg (· % 2) he
      norm_num [Int.mul_emod,Int.add_emod,Int.sub_emod,hh,hq] at h1
      have := four_even z
      omega
    have h1 := congrArg (· % 8) he
    rw [add_zero,one_mul,mul_comm (H-2*y^2),Int.add_emod,
        Int.mul_emod H,odd_sq z hw,Int.mul_emod q,hm] at h1
    have := four_even a
    change (q*x) % 8 = H % 8 ∨ (q*x) % 8 = (H+2) % 8
    rw [Int.mul_emod q x]
    omega
  · have hw : z = 2*(z/2) := by
      have h1 := congrArg (· % 2) he
      norm_num [Int.mul_emod,Int.add_emod,hh,hq] at h1
      have := four_even z
      omega
    have h' : a^2 + 2*H*(z/2)^2=q*(H-2*y^2) := by
      rw [hw] at he
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination he
    have ha : a % 2=1 := by
      have h1 := congrArg (· % 2) h'
      norm_num [Int.mul_emod,Int.add_emod,Int.sub_emod,hh,hq] at h1
      have := four_even a
      omega
    have h1 := congrArg (· % 8) h'
    have hd : 2*H*(z/2)^2 % 8 = 2*H*((z/2) % 2) % 8 := by
      have hv : (z/2)^2 ≡ (z/2) % 2 [ZMOD 4] := by
        unfold Int.ModEq
        have := four_even (z/2)
        omega
      obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hv
      exact Int.modEq_iff_dvd.mpr ⟨H*t,by linear_combination (2*H)*ht⟩
    rw [Int.add_emod,odd_sq a ha,hd,Int.mul_emod q,hm] at h1
    change (q*x) % 8 = 1 % 8 ∨ (q*x) % 8 = (1+2*H) % 8
    rw [Int.mul_emod q x]
    rcases show (z/2) % 2=0 ∨ (z/2) % 2=1 by omega with ha|ha <;>
      rw [ha] at h1 <;> simp only [mul_zero,mul_one] at h1 <;> omega

lemma local_shift {N H q b : ℤ} {m : ℕ} (hb : b = 0 ∨ b = 1) (hq : q % 2=1)
    (he : H + 2*4^m*(1+b)*q = N) (ho : localOK H q b) :
    localOK (N-2*4^m*(1+b)) q b := by
  let W := N-2*4^m*(1+b)
  have he' : W-H=2*4^m*(1+b)*(q-1) := by unfold W;linear_combination -he
  have hs : W % 4=H % 4 := by
    obtain ⟨a,ha⟩ := show 2 ∣ q-1 by omega
    rw [ha] at he'
    exact (Int.modEq_iff_dvd.mpr ⟨4^m*(1+b)*a,by linear_combination he'⟩ :
      H ≡ W [ZMOD 4]).symm
  change localOK W q b
  unfold localOK at ho ⊢
  simp only [hs]
  rcases hb with rfl|rfl
  · have h1 : (q*W-W) % 8 = (q*H-H) % 8 := by
      obtain ⟨a,ha⟩ := show 2 ∣ q-1 by omega
      obtain ⟨c,hc⟩ := show 4 ∣ W-H by omega
      apply Eq.symm
      exact Int.modEq_iff_dvd.mpr ⟨a*c,by linear_combination (W-H)*ha+2*a*hc⟩
    have h2 : q*(W-2) = q*W-2*q := by ring
    have h3 : q*(H-2) = q*H-2*q := by ring
    split_ifs at ho ⊢ <;> omega
  · have hw : W % 8=H % 8 := by
      obtain ⟨a,ha⟩ := show 2 ∣ q-1 by omega
      rw [ha] at he'
      exact (Int.modEq_iff_dvd.mpr ⟨4^m*a,by linear_combination he'⟩ :
        H ≡ W [ZMOD 8]).symm
    have h1 : q*W % 8=q*H % 8 := Int.ModEq.mul_left q hw
    have h2 : q*(W-2) = q*W-2*q := by ring
    have h3 : q*(H-2) = q*H-2*q := by ring
    split_ifs at ho ⊢ <;> omega

def lane (W b : ℤ) (i : Bool) : ℤ :=
  (if W % 4 = 1 then W else W-2) *
    (if b=0 then if i then W+2 else W else if i then 1+2*W else 1)

lemma local_lane {W q b : ℤ} (hw : W % 2=1) (ho : localOK W q b) :
    ∃ i : Bool, q ≡ lane W b i [ZMOD 8] := by
  let a := if W % 4=1 then W else W-2
  have ha : a^2 ≡ 1 [ZMOD 8] := odd_sq a (by unfold a;split <;> omega)
  have he : q ≡ a * (q*a) [ZMOD 8] := by
    rw [show a*(q*a)=q*a^2 by ring]
    simpa only [mul_one] using ha.symm.mul_left q
  rcases ho with ho|ho
  · exact ⟨false,he.trans (Int.ModEq.mul_left _ ho)⟩
  · exact ⟨true,he.trans (Int.ModEq.mul_left _ ho)⟩

def twoClass (n k m : ℕ) (b : ℤ) (i : Bool) : ℤ :=
  (3:ℤ)^(k+1) * lane (6*n+1-2*4^m*(1+b)) b i

lemma two_class {m : ℕ} {b c : ℤ} (hb : b=0 ∨ b=1) (hc : c % 2=1)
    (hm : Match n k v w)
    (he : 6*(n:ℤ)+1-innerQ v w = 12*3^k * (4^m*(1+b)*c)) :
    ∃ i : Bool, c ≡ twoClass n k m b i [ZMOD 8] := by
  obtain ⟨s,hs,hj⟩ := hm.1
  obtain ⟨u,t,ha,ha'⟩ := decompose (pointK hm.left) (pointK hm.right)
  have hu := lengths (pointK hm.left) (pointK hm.right) ha ha'
  rw [show innerQ (K v) (K w) = innerQ v w by simp only [K,innerQ];ring] at hu
  let q := (3:ℤ)^(k+1)*c
  let H := 6*(n:ℤ)+1-2*4^m*(1+b)*q
  have hq : q % 2=1 := by
    have hp : Odd ((3:ℤ)^(k+1)) := (by decide : Odd (3:ℤ)).pow
    exact Int.odd_iff.mp (hp.mul (Int.odd_iff.mpr hc))
  have hh : H % 2=1 := by unfold H;ring_nf;omega
  have hu' : eu u=2*H := by
    unfold H q
    rw [pow_succ]
    linear_combination hu.1 - he
  have ht : eu t=4^(m+1)*((1+b)*q) := by
    unfold q
    rw [pow_succ,pow_succ]
    linear_combination hu.2.1+he
  obtain ⟨z,hz,hz'⟩ := unscale ht
  have hu₁ := (parity hm.left.1).1
  have hx : v.x % 2 = w.x % 2 ∧ (v.x+v.b) % 4 = (w.x+w.b) % 4 := by
    cases s <;> simp only [Route.residue] at hs hj <;> omega
  have hy := y_parity hm.left hm.right hx.1 (by omega)
  obtain ⟨h₁,h₂,h₃⟩ : u.x % 2=1 ∧ u.b % 2=1 ∧ u.y % 2=0 := by
    simp only [lift,K,V.scale,V.plus,V.mk.injEq] at ha ha'
    omega
  have ho : u.dot z=0 := by
    have h := hu.2.2
    rw [hz,V.dot_scale] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨y,x,a,h₄,h₅⟩ := local_equation hu' hz' ho h₁ h₂ h₃
  have hw : (6*(n:ℤ)+1-2*4^m*(1+b)) % 2=1 := by ring_nf;omega
  obtain ⟨i,hi⟩ := local_lane hw (local_shift hb hq (by unfold H;ring)
    (local_mod hb hh hq h₄ h₅))
  refine ⟨i,Int.ModEq.trans ?_ (hi.mul_left _)⟩
  have hp : (3:ℤ)^(k+1)*3^(k+1) ≡ 1 [ZMOD 8] := by
    rw [← mul_pow]
    simpa only [one_pow] using (show (3:ℤ)*3 ≡ 1 [ZMOD 8] by decide).pow (k+1)
  unfold q
  rw [← mul_assoc]
  simpa only [one_mul] using hp.symm.mul_right c

end Polygonal456.Frame
end

section
namespace Polygonal456.Sieve
open Polygonal345 Plane Grid Polygonal456.Frame

variable {n k d : ℕ} {v w : V}

def residue (n k j : ℕ) (i : Bool) :=
  (twoClass n k (j/2) (j % 2:ℕ) i % 8).toNat

lemma lane_props (W A b : ℤ) (hW : W % 2=1) (hA : A % 2=1) :
    (A*lane W b false) % 2=1 ∧ (A*lane W b true) % 2=1 ∧
    (A*lane W b false) % 4 ≠ (A*lane W b true) % 4 := by
  let z := if W % 4=1 then W else W-2
  have hz : z % 2=1 := by unfold z;split <;> omega
  have op {x y : ℤ} (hx : x % 2=1) (hy : y % 2=1) : (x*y) % 2=1 := by
    rw [Int.mul_emod,hx,hy];decide
  have h := op hA hz
  unfold lane
  simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
  by_cases he : b=0
  · simp only [ite_eq_left he]
    change (A*z*W) % 2=1 ∧ (A*z*(W+2)) % 2=1 ∧ (A*z*W) % 4 ≠ (A*z*(W+2)) % 4
    rw [mul_add]
    have := op h hW
    omega
  · simp only [ite_eq_right he,mul_one]
    change (A*z) % 2=1 ∧ (A*z*(1+2*W)) % 2=1 ∧ (A*z) % 4 ≠ (A*z*(1+2*W)) % 4
    rw [show A*z*(1+2*W)=A*z+2*(A*z*W) by ring]
    have := op h hW
    omega

lemma properties (n k j : ℕ) :
    residue n k j false % 2 = 1 ∧ residue n k j true % 2 = 1 ∧
      residue n k j false % 4 ≠ residue n k j true % 4 := by
  have hA : ((3:ℤ)^(k+1)) % 2=1 := Int.odd_iff.mp ((by decide : Odd (3:ℤ)).pow)
  have hW : (6*(n:ℤ)+1-2*4^(j/2)*(1+((j % 2:ℕ):ℤ))) % 2=1 := by ring_nf;omega
  have ht := lane_props _ _ ((j % 2:ℕ):ℤ) hW hA
  unfold residue twoClass
  omega

def binary (n k : ℕ) : Lanes where
  a j := residue n k j false
  b j := residue n k j true
  odd₁ j := (properties n k j).1
  odd₂ j := (properties n k j).2.1
  sep j := (properties n k j).2.2

lemma binary_one (hd : 0 < d) (hm : Match n k v w)
    (he : 6*(n:ℤ)+1-innerQ v w = 12*3^k*d) : layer (binary n k) d = 1 := by
  obtain ⟨j,c,hc,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  have h : (d:ℤ)=4^(j/2)*(1+((j % 2:ℕ):ℤ))*c := by
    rw [heq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    have hj := Nat.div_add_mod j 2
    conv_lhs => arg 2;rw [← hj]
    rw [pow_add,pow_mul]
    rcases show j % 2=0 ∨ j % 2=1 by omega with hh|hh <;> rw [hh] <;> push_cast <;> ring
  rw [h] at he
  obtain ⟨i,hi⟩ := two_class (b:=((j % 2:ℕ):ℤ)) (by omega) (by omega : (c:ℤ) % 2=1) hm he
  apply layer_one (binary n k) heq (by omega)
  change c % 8=residue n k j false % 8 ∨ c % 8=residue n k j true % 8
  unfold residue
  unfold Int.ModEq at hi
  cases i <;> omega

end Polygonal456.Sieve
end

section
/-! Counting exponent choices by the product of the local factors. -/

namespace Polygonal456.Frame
open Polygonal345 Plane Route Finset

variable {ι : Type*} {n h D d j m p : ℕ} {A B F : ℤ}

lemma mem_places :
    p ∈ places h D ↔ (p.Prime ∧ p ∣ h*D ∧ h*D ≠ 0) ∧ 3 < p := by
  rw [places,mem_filter,Nat.mem_primeFactors]

lemma outside (hh : 0 < h) (hd : 0 < D) (hx : (p:ℤ) ∣ F)
    (hc : ¬(2:ℤ) ∣ F) (hc' : ¬(3:ℤ) ∣ F)
    (hy : F ∣ 2*(h:ℤ) ∨ F ∣ 2*(D:ℤ)) (hp : p.Prime) : p ∈ places h D := by
  have hl : 3 < p := by
    have ht := hp.two_le
    by_contra! t
    rcases show p=2 ∨ p=3 by omega with h|h
    · exact hc (by simpa [h] using hx)
    · exact hc' (by simpa [h] using hx)
  refine mem_places.mpr ⟨⟨hp,?_,by positivity⟩,hl⟩
  have aux {u : ℕ} (ho : F ∣ 2*(u:ℤ)) : p ∣ u := by
    have hn := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp (hx.trans ho)
    exact_mod_cast hn.resolve_left (large_not_dvd hp hl).1
  exact hp.dvd_mul.mpr (hy.imp aux aux)

lemma recover {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (he : ∀ p, p.Prime → level p x = level p y) : x=y := by
  have h : x.natAbs = y.natAbs := by
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p.Prime
    · exact he p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

lemma counted_indices [Fintype ι] (U T : ι → V) (ha : 0 < A) (hb : 0 < B)
    (h₄ : ¬(4:ℤ) ∣ A) (k₄ : ¬(4:ℤ) ∣ B)
    (hu : ∀ i, eu (U i) = A) (ht : ∀ i, eu (T i) = B)
    (ho : ∀ i, (U i).dot (T i) = 0) (hp : ∀ i, Positioned (U i) (T i))
    (hs : ∀ z : ℤ, z ∣ A → z ∣ B → Squarefree z)
    (hi : ∀ i j, U i = U j → T i = T j → i = j)
    (hh : 0 < h) (hd : 0 < D) (he : A = 2*h) (hf : ((2:ℤ)^m)^2*B = 2*D)
    (h3 : ¬3 ∣ h) (hsf : Squarefree (h+D)) :
    Fintype.card ι ≤ 2 * price h D := by
  classical
  obtain ⟨F,G,hm,hin⟩ := bind U T ha hb h₄ k₄ hu ht ho hp hs
  have hx (i : ι) (p : ℕ) (h : p ∉ places h D) (hp : p.Prime) :
      level p (F i) = 0 ∧ level p (G i) = 0 := by
    obtain ⟨_,_,hF,hG,h₂,k₂,k₃,_⟩ := hm i
    rw [he] at hF
    have h₃ : ¬(3:ℤ) ∣ F i := fun t =>
      h3 (by exact_mod_cast (Int.prime_three.dvd_mul.mp (t.trans hF)).resolve_left (by decide))
    exact ⟨level_zero (fun t => h (outside hh hd t h₂ h₃ (.inl hF) hp)),
      level_zero (fun t => h (outside hh hd t k₂ k₃
        (.inr (by rw [← hf];exact dvd_mul_of_dvd_right hG _)) hp))⟩
  have ok (i : ι) (p : places h D) :
      feasible h D p.val (level p.val (F i)) (level p.val (G i)) := by
    obtain ⟨⟨hp,_,_⟩,hl⟩ := mem_places.mp p.property
    obtain ⟨_,_,hF,hG,_,_,_,ht⟩ := hm i
    exact feasible_code hp hl hh hd hsf he hf
      (fun hl' => (large_not_dvd hp hl).1 ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hl'))
      ht hF hG
  let fn : ι → Bool × ((p : places h D) → Fin (toll h D p.val)) :=
    fun i => (decide ((T i).y % 3 = 1),fun p => ⟨coupon h D p.val (level p.val (F i))
      (level p.val (G i)),(ok i p).below (mem_places.mp p.property).1.1 hh hd⟩)
  have inj : Function.Injective fn := by
    intro i k he
    obtain ⟨ht,he⟩ := Prod.mk.inj he
    have hv (p : ℕ) (hp : p.Prime) :
        level p (F i) = level p (F k) ∧ level p (G i) = level p (G k) := by
      by_cases hq : p ∈ places h D
      · let q : places h D := ⟨p,hq⟩
        exact (ok i q).unique (ok k q) (congrArg Fin.val (congrFun he q))
      · rw [(hx i p hq hp).1,(hx k p hq hp).1,(hx i p hq hp).2,(hx k p hq hp).2]
        exact ⟨rfl,rfl⟩
    have hF := recover (hm i).1 (hm k).1 (fun p hp => (hv p hp).1)
    have hG := recover (hm i).2.1 (hm k).2.1 (fun p hp => (hv p hp).2)
    exact hi i k (hin i k hF hG ht).1 (hin i k hF hG ht).2
  apply (Fintype.card_le_of_injective fn inj).trans
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_pi]
  simp only [Fintype.card_fin,price,← Finset.prod_attach (places h D) (toll h D)]
  exact le_rfl

end Polygonal456.Frame
end

section
/-! Local prime restrictions for matched points at a fixed inner product. -/

namespace Polygonal456.Frame
open Polygonal345 Plane Route Finset
variable {ι : Type*} {n j d h : ℕ}

theorem fixed_local [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (h1 : ∀ i, Point n (v i)) (h2 : ∀ i, Point n (w i))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^j*d)
    (hr : ∀ i, ∃ s, residue (v i) s ∧ residue (w i) s)
    (hb : ∀ i, backward (v i) ≠ backward (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^j*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) :
    Fintype.card ι ≤ 2 * price h (6*3^j*d) := by
  have hn' : 6*(n:ℤ)+1 = h + 6*3^j*d := by exact_mod_cast hn
  obtain ⟨e,a,ha,h4,he⟩ := strip (b := (d:ℤ)) (by omega) 4 (by decide)
  norm_num at he h4
  let A : ℤ := 2*h
  let B : ℤ := 3^(j+1)*a
  have hB : 0 < B := by unfold B; positivity
  have hb4 : ¬(4:ℤ) ∣ B := fun h => h4 ((show IsCoprime (4:ℤ) (3^(j+1)) from
    (show IsCoprime (4:ℤ) 3 from ⟨1,-1,by decide⟩).pow_right).dvd_of_dvd_mul_left h)
  have heq : A + 4^(e+1)*B = 2*(6*(n:ℤ)+1) := by
    unfold A B
    rw [hn',he,pow_succ,pow_succ]
    ring
  have hs' : ∀ z : ℤ, z ∣ A → z ∣ B → Squarefree z := by
    intro z hz hy r t
    apply squarefree_twice hs r
    rw [← heq]
    exact t.trans (dvd_add hz (dvd_mul_of_dvd_right hy _))
  have ha4 : ¬(4:ℤ) ∣ A := by
    have hodd : ¬(2:ℤ) ∣ (h:ℤ) := by
      rw [show (h:ℤ) = 6*(n:ℤ)+1-6*3^j*d by omega,mul_assoc 6 (3^j : ℤ)]
      omega
    exact fun hl => hodd ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hl)
  have hl (i : ι) := Grid.pointK (h1 i)
  have hk (i : ι) := Grid.pointK (h2 i)
  choose u z hu hz using fun i => decompose (hl i) (hk i)
  have key (i : ι) : eu (u i) = A ∧ eu (z i) = 4^(e+1)*B ∧ (u i).dot (z i) = 0 := by
    have H := lengths (hl i) (hk i) (hu i) (hz i)
    rw [show innerQ (Grid.K (v i)) (Grid.K (w i)) = innerQ (v i) (w i) by
      simp only [innerQ,Grid.K]; ring] at H
    have hh' := hx i
    have hh'' : A = 2*h := rfl
    have e₁ : eu (u i) = A := by linear_combination H.1 + 2*hn' - hh' - hh''
    exact ⟨e₁,by omega,H.2.2⟩
  choose t ht ht' using fun i => unscale (key i).2.1
  refine counted_indices (m := e+1) u t (by unfold A; positivity : 0 < A) hB ha4 hb4
    (fun i => (key i).1) ht' ?_ ?_ hs' ?_ hh (by positivity) rfl ?_ ?_ (hn ▸ hs)
  · intro i
    have hi' := (key i).2.2
    rw [ht i,V.dot_scale] at hi'
    exact (mul_eq_zero.mp hi').resolve_left (by positivity)
  · intro i
    obtain ⟨s,hi,hj⟩ := hr i
    have H := where_pair (h1 i) (h2 i) hi hj (hb i) (hu i) (hz i)
    rw [ht i] at H
    exact H.shrink
  · intro i l h₁ h₂
    have inv (p q : V) (e : lift (Grid.K p) = lift (Grid.K q)) : p = q := by
      have := congrArg Grid.K (lift_inj e)
      simpa only [Grid.K,neg_neg] using this
    exact hi i l (inv _ _ (by rw [hu,hu,h₁,ht,ht,h₂])) (inv _ _ (by rw [hz,hz,h₁,ht,ht,h₂]))
  · unfold B
    push_cast
    rw [he,← pow_mul,show 2^( (e+1)*2) = (4:ℤ)^(e+1) by rw [mul_comm,pow_mul];rfl,pow_succ,pow_succ]
    ring
  · intro hh
    have h3 : 3 ∣ 6*n+1 := by
      rw [hn]
      exact dvd_add hh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
    omega

end Polygonal456.Frame

namespace Polygonal456.Grid
open Polygonal345 Plane Route Polygonal456.Frame Finset
variable {ι : Type*} {n k h d j : ℕ}

theorem by_length_local [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^j*d) (h₃ : ¬3 ∣ d)
    (hm : ∀ i, Match n k (v i) (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^j*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) (L : ℕ) (hl : k + L = j+1) :
    Fintype.card ι ≤ L * (2 * price h (6*3^j*d)) := by
  classical
  induction L generalizing k ι with
  | zero =>
    rw [zero_mul,Nat.le_zero]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun i => ?_⟩
    have he := (hm i).multiple
    rw [hx,show k = j+1 by omega,pow_succ,← mul_assoc] at he
    have ht : (3:ℤ) ∣ d := (mul_dvd_mul_iff_left (by positivity : (12:ℤ)*3^j ≠ 0)).mp he
    exact h₃ (by exact_mod_cast ht)
  | succ L ih =>
    let P (i : ι) := backward (v i) = backward (w i)
    have hneq : Fintype.card {i // ¬P i} ≤ 2 * price h (6*3^j*d) := by
      exact fixed_local (fun i : {i // ¬P i} => v i.val) (fun i => w i.val) hs
        (fun i => (hm _).left) (fun i => (hm _).right) hh hd hn (fun i => (hm _).1)
        (fun i => i.property) (fun i => hx _) (fun i l h t => Subtype.ext (hi _ _ h t))
    choose u z hmatch hinner hu hz using fun i : {i // P i} => (hm i.val).lift i.property
    have helper {f t : {i // P i} → V} (hf : ∀ i, Point n (f i))
        (ht : ∀ i, ∃ a, (turn a).act (f i) = V.scale 3 (t i))
        (i r : {i // P i}) (hir : f i = f r) : t i = t r := by
      obtain ⟨_,he⟩ := ht i
      obtain ⟨_,hg⟩ := ht r
      rw [hir] at he
      exact (determined (hf r) he hg).2
    have heq : Fintype.card {i // P i} ≤ L * (2 * price h (6*3^j*d)) := by
      refine ih u z hmatch (fun i => by rw [hinner]; exact hx _) ?_ (by omega)
      intro i r a b
      exact Subtype.ext (hi _ _ (helper (fun i => (hmatch i).left) hu i r a)
        (helper (fun i => (hmatch i).right) hz i r b))
    rw [Fintype.card_subtype_compl] at hneq
    rw [Nat.succ_mul]
    omega

theorem local_pair_bound [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^k*d)
    (hm : ∀ i, Match n k (v i) (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^k*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) :
    Fintype.card ι ≤ (d.factorization 3 + 1) * (2 * price h (6*3^k*d)) := by
  obtain ⟨e,a,h₃,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 3 (by decide)
  have ha : 0 < a := by by_contra! le; rw [he,show a=0 by omega,mul_zero] at hd; omega
  have h₁ : 6*n+1 = h + 6*3^(k+e)*a := by rw [hn,he,pow_add]; ring
  have h₂ (i : ι) : 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^(k+e)*a := by
    rw [hx,he,pow_add]; push_cast; ring
  have h3 : d.factorization 3 = e := by
    rw [he,Nat.factorization_mul (by positivity) ha.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h₃,add_zero,Nat.prime_three.factorization_pow]
    simp
  rw [h3,show 6*3^k*d = 6*3^(k+e)*a by rw [he,pow_add];ring]
  exact by_length_local v w hs hh ha h₁ h₃ hm h₂ hi (e+1) (by omega)

end Polygonal456.Grid
end

section
/-! Bound the total weighted collision count using the local factors. -/

noncomputable section
namespace Polygonal456.Sieve
open Polygonal345 Plane Grid Polygonal456.Frame Finset Caps
open scoped RealInnerProductSpace

def cost (N C : ℕ) (l : Lanes) (d : ℕ) :=
  (((d.factorization 3):ℝ)+1) * (layer l d * price (N-C*d) (C*d))

def Budget (N C m : ℕ) (X B : ℝ) :=
  ∀ (l : Lanes) (S : Sample m X), ∑ d ∈ Ioc 0 m,S.w d * (cost N C l d / tilt X d) ≤ B * X

variable {n k m : ℕ} {p : V × V → ℕ} {s : Finset (V × V)} {a δ X B : ℝ}

lemma cost_pos (N C : ℕ) (l : Lanes) (d : ℕ) : 0 ≤ cost N C l d :=
  mul_nonneg (by positivity) (mul_nonneg (layer_range _ _).1 (by positivity))

lemma collision (hs : Squarefree (6*n+1))
    (hm : ∀ i ∈ s, Match n k i.1 i.2)
    (he : ∀ i ∈ s, 6*(n:ℤ)+1 - innerQ i.1 i.2 = 12*3^k*p i)
    {d : ℕ} (hd : 0 < d) (hn : 6*3^k*d < 6*n+1) :
    ((s.filter (fun i => p i = d)).card:ℝ) ≤ 2 * cost (6*n+1) (6*3^k) (binary n k) d := by
  let t := s.filter fun i => p i = d
  by_cases h : t.Nonempty
  · have hm' (i : t) := hm _ (mem_filter.mp i.property).1
    have he' (i : t) : 6*(n:ℤ)+1 - innerQ i.val.1 i.val.2 = 12*3^k*d :=
      (he _ (mem_filter.mp i.property).1).trans (by rw [(mem_filter.mp i.property).2])
    have ht := local_pair_bound (fun i : t => i.val.1) (fun i => i.val.2) hs
      (Nat.sub_pos_of_lt hn) hd (Nat.sub_add_cancel hn.le).symm hm' he'
      (fun _ _ hl hr => Subtype.ext (Prod.ext hl hr))
    obtain ⟨i,hi⟩ := h
    rw [Fintype.card_coe] at ht
    rw [cost,binary_one hd (hm' ⟨i,hi⟩) (he' ⟨i,hi⟩),one_mul,mul_left_comm]
    exact_mod_cast ht
  · change (t.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (cost_pos _ _ _ _)

theorem joint (hs : Squarefree (6*n+1))
    (hm : ∀ i ∈ s, Match n k i.1 i.2)
    (he : ∀ i ∈ s, 6*(n:ℤ)+1 - innerQ i.1 i.2 = 12*3^k*p i)
    (hp : ∀ i ∈ s, 0 < p i)
    (ha : 0 < a) (hu : a < 1) (hδ : 0 < δ)
    (h₁ : δ*m < 1) (h₂ : 2*(1-a^2) < δ*(m+1)) (hn : 6*3^k*m < 6*n+1)
    (ht : (1-a)/δ < m) (hx : 1 ≤ X) (hX : X = (1-a)/δ)
    (hb : Budget (6*n+1) (6*3^k) m X B) :
    (∑ i ∈ s,kernel a (δ*p i)) ≤ 2*B*((1-a)/δ) := by
  let t := s.filter fun i => p i ≤ m
  have h₀ : (∑ i ∈ t,kernel a (δ*p i)) = ∑ i ∈ s,kernel a (δ*p i) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hh
    have hj : m+1 ≤ p i := not_le.mp fun h => hh (mem_filter.mpr ⟨hi,h⟩)
    exact kernel_vanish ha (h₂.trans_le (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hj : (m:ℝ)+1 ≤ p i) hδ.le)) (by positivity)
  have hi : ∀ i ∈ t,p i ∈ Ioc 0 m := by
    intro i h
    exact mem_Ioc.mpr ⟨hp _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨S,hS⟩ := kernel_sample ha hu hδ h₁ ht hx hX
  rw [← h₀,← sum_fiberwise_of_maps_to' hi (fun d => kernel a (δ*d))]
  calc
    _ ≤ 2 * ∑ d ∈ Ioc 0 m, S.w d * (cost (6*n+1) (6*3^k) (binary n k) d / tilt X d) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hd' := mem_Ioc.mp hd
      have ht' := tilt_positive (zero_lt_one.trans_le hx) hd'.1
      have hc := collision (s := t) hs (fun _ hj => hm _ (mem_filter.mp hj).1)
        (fun _ hj => he _ (mem_filter.mp hj).1) hd'.1
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd'.2) hn)
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hc (kernel_nonneg hu _)).trans
      rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ ht']
      linarith only [mul_le_mul_of_nonneg_right (hS d hd'.2)
        (cost_pos (6*n+1) (6*3^k) (binary n k) d)]
    _ ≤ 2 * (B*X) := mul_le_mul_of_nonneg_left (hb _ S) (by positivity)
    _ = _ := by rw [hX,mul_assoc]

end Polygonal456.Sieve
end
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list149 : List Packet := [
  ⟨⟨⟨149,0,44,0x941d8e384f2c931f1c1e4b940e0e1d28f80e1181a927bd9a8ce8c950e471c2369910c0f0d1e951d1d0e28f80def81a92846667368c91706148289527727173e191704848a8f8620a8c1d56c1c4bc1cf90487b248100234a494b1e90487070a8f795f9729a27062aaf59c93777b3a5d9469757674e1934c774c68f861f68c1d59423c441cf924c86762d01814e4d4f4b92774c7768f79607729a28fdd650d9c885d82187d56145f5c5ee18c494f522177e9c44d1e17d1b8bf1f38a4f8d8f241a5c4d4e4cb48d525d491db8c1cc501c381188b324d89499320233f2c4b484ab48e5d524f1db681ec981c3910c88324d8b5258632f7b3f505351e18f4f495d217669f47d1e195098771f38c5a19948a882b585b59e1884e4b5521766a0c7d1e16b368891f38e4b7e2f237e61494a48b489555a4e1db8c234501c37f2784d24d8d4e2383340d704c4f4db48a5a554b1db68214981c36f3387d24d8f551f5167178b575456e18b4b4e5a2177ea3c4d1e183248411f383861964403137848785e18112874d56f861fe741758620c9228f81874a5b73492a858684e1834d861256f7a1fe8c1757a20c6e28f82124b722f647e1013114b82864d8765f8b62796a4a6fd16b0e14804d8e94944c104f4c4e4b808712865ff8b63796a7a77cb698de487816a90770558838082e18683194a96f86202741757a1f46e28f85191691701e381b181a1e854a8183a5f8b5d996a4a906ea4f614868385060c9042818280e187814a1996f7a2028c175861f49228f844a130b027779484b491e841983819ff8b5c996a7a8874a675e47b093f867879060b080a4b79220a7456f825f37897285dbe92e8c790a8e0c43858a080b094b7b74092256f7c60b8497279e4e6ee8c7a22735e8c1c6d202321e17a09740a65f8922a9226572104aa22f7874466e031015767577e1780a22095ff8f2329e265760d49e1cf7f01921522158c0300021e7e02257396f8260d789727a6426d68c7d256081474762272426e17d730102a5f891d6922658e2fc5622f7e02620a16807f0003011e7f01732596f7c5f584972865b29168c7c737b3f7d4e30717270e17c2502019ff8f1ce9e2658a32c621cf70912c3f523580909190e17069637c28f7a1f6741d56c23cbc1cf72632a73262d6e616260b4717c91691db999fe591e78e2e48c27171698b5f1c60366b686ab472917c631db6c9dab31e77c20c56271737c596f15683c7e7d7fe1736369911ff71232622658a0d4621cf74786e541457197a797be174666f931ff711ce622657632c9e1cf766f8062750c136d6e6cb4759378661db99a02591e77211c7427175663578503e31646765b47678936f1db6ca26b31e7841f4aa27177934d071c896a939292e1776f667828f7a20a741d5941c4441cf63720d877f1856707371b469471e435db66a02a71e78e11c8c271611e1c1c78760e1c1f1db46b4372475db84a3a9b1878632ca421162471e4c307d014546441e6a72431e6176a621a2a4a8c4f29165c604354671c1f004142401e681e477261788639ae9ba806a2b55cc670f73567b040d0d0e0cb46e753a3e9db8da32891878c35c92211653a0c0b4c704e383b394b6d3e0f75a17915d354a4a85ec6a4e5c66750590409194777476b46f0f3e3a9db939da4d1e78420caa271643e6f3b4925743c3f3d4b6c3a750fa179761b909ba91f5680dcc6b1f10504e3b1f1d1e1cb4613571315db8d9ce89187740a46e2116971656a69303b737072b463311f355db93a264d1e77c1f4562716a355545675a643734361e621f31716179162d54a4a7a53a5b65c683163858365853330321e6071351f617975e5909ba6e4aa7f5cc6f760437760b22747775b4660d2b2f9db669fea71e7722e4742716d2b0529617a57292a284b652f760da176a5dfa2a4a73f0e6ee5c6e0d0f2f658a4f0f0c0eb467762f2b9db849c69b1877a0d45c2116c2f7d54281b752d2e2c4b642b0d76a17885c7ae9ba7fd5e4adcc54367b04624050343735b4508f1a5826b921f88c1c36d110a71bd561a170f900746181b19e15158368f1b7939e47724193338a11f3558f5c2845552d8d8e8ce15236581a217819c4b31e1831b8411f357589315808e185a595bb4531a8f361ab7a2308c283890e09b1bd50464518813a59444745b4541b8b5c26b86228a41c373230b91bd528b8242221265898a88e1555c461b21799a0c831e195368771f3511b5b90445b4a191a18e156465c8b1b77b9cca7241752a8471f3535c87020283075e5d5fb4578b1b461ab8623074283770e0651bd5c53132d6f6273515250b4588811391ab7a1d08c28377320651bd5e11085b6f6f8f131012e1593953881b793a1c772416d0c85f1f35d886f616a335d8a898be15a53391121781a3cb31e17d248bf1f35f39647f3626453b383ab45b11885326b922088c1c3932f0591bd58571287014509555654b45c138c291ab861d074283893209b1bd5a8c037b9336418e8d8fe15d295713217999f4831e16b098891f35913303463501c111210e15e57298c1b77ba34a72418b158b91f35b297563085f512b282ab45f8c135726b861d8a41c38d1d0471bd4b8e6c206f61088c8f8db4498489905db741ccb01c37f1884d24d49890619896a788b888ab44b908e845db98214681c3913388324d4a8405111234498685871e4a8e90895ff74e3769a7a884b6675e448901a2c572b849190911e4889848e68f86e078d9a2705d6af59c4f8a45006c4824888b89b44e8d80929db74234b01c381278b324d4d8017396c59268281834b4d928a8d9ff74dc969a7a77f4a98de44e8d1d32574d868f8c8eb44f8a92809db981ec681c36f0c87d24d4c923f6c8e3c4b9293934b4c808d8aa8f86df98d9a28fe2a50d9c2b6d387c88417a6f6c6e4b3a235b2ca1795e215da4a73cf26ee5c295b6d1f725e0a595a58b4392c6d23a6b7a2285c1c38d230471bd2a2377610e54532122204b3b6d2c5b9b780e35aba3289d9abcde4282c1f1263371e2e2d2fb4385b236d9ab711dc5625385248a718d2f6c5b232043436e6d6f4b3e153228a1777e39519ba7fea24adcc2d32010363810b303331b43d286c15a6b8c220682837d1407727d2e152c224952471714164b3f6c28329b76eddd57a028dd6ab0db42c28221918145f2a292bb43c32156c9ab8f224aa253851b8a718d330691674b8c8d0407051e412d68345b76bde75da029052ea95b43168221e0721716a696b1e4334062d61768e1b6f9ba6e7567f5cc322d2d5c1e09052f2c2eb44206346866b741e0982837d2c07727d30346586267448363537b440682d065ab951f49e2538d2d88f18d372631352266672427251e45546a305b795def81a329473e9d5e4356a896923135b686b691e473026546176edd3aba4a7a6c65b65c3654235f802f1a565557b44626306a66b6e208741c36d2f0a71bd3430040d45822f323133b4446a54265ab6b20c622538d1288f18d3b210b1b1f87442320224b2a655f3c9b795e1181a326bcc262de4395f6d123875525d5e5cb4293c2165a6b6e1f8741c393110591bd3a656a67840e776764664b2b213c5fa176ee2daba4a85d3aa4e5c383c490e65204d3e3d3fb4285f65219ab6b1f462253732d87118d3f16843f1f24551417154b2e6442389b76be195da026fed256db43d423b00661d20404341b42d381664a6b7422098283831408927d3e648f488371876665674b2f163842a1768de56f9ba91caa80dcc3c3820706778663a393bb42c4264169ab9520c9e253731287118d436070806938396261631e313d054461777dc7519ba8055eb55cc410565654e081d0704061e3344603d5b76ee2357a02726964f5b4423d5258875d763f3c3eb43260440566b8c1e068283832c08927d40444e47868d95464547b430053d605ab8f1dcaa2537b2485918d4762601e4c8b4c6063611e3550274061795ddf5da4a8c70e9165c45276c5d90860f2526241e374062505b780dcbaba3276666435e446503586540a02525153b43662402766b7a1d85c1c3731d0b91bd44404525100f03424143b4342750625ab71224562537b1b85918d232a092f1c930c282b294b217a3b245b77f5cb54a3289e66bcde4213b078d6d4a54393a384b23242a7a5b76a5ef7ea326bf3e62de4227a5792930268787b79e1222a243b65f771d66e265722fcaa22f20248627874b33262527e1203b7a2a56f801f280295802548016f27450f3e0992114744461e26377d209b77f63554a327659a435e4257d501814631b7f7c7ee125204537a5f7722a6e2658e1045622f2637372b15033e3536341e2745207d9b76a6117ea32944c29d5e424208961223234222123e1247d374596f8020e80295801ac8016f0f67880526676c656664b40d956e085db729ce771878c0a4922110d6e3f2c1944826c6f6db40f0867955db7ba3a651877a32c5c2110e953684222e329494951e0e67086e68f7f6117ea928459a7368c0c081a0f16517d0a090b1e0c6e95675ff9a605b4a027e5e28556c1359311b3f22605b585ae111825e075b7849cc592418b2a8b91f3115e5e491b398e5c5f5de1130759825b76c9e4892416d3385f1f312823b797773178083814b1259075e65f74dd969a4a6feeab0e1410074b0e8c5c6f0506044b105e825956f7adf975a927fe2a80d6c04001d7d1a19880201034b0441331025f94603a89a27ddee86d6c06337d480806043132301e051000411b794619a2a02906d2a95b405416e451b7c7b4340421e060010331b7915dda8a027256a4f5b4071064276f8f401211134b0733410016f856078aa927fdd680d6c1b510a7970723a535052e11a5685149b784a345924175158471f319858f6b51115a8784861e19145156a5f74e2769a4a905164f6141a569290882312545755e11b5114859b76ca1c89241930c8a11f31814620b2f847c1615171e1885565196f7ae0775a92805d67f56c1f6b7114732a28696a68b41e6194039db72a32771877435c6e2111d943f3e636e359595944b1d036b61a8f7f5ef7ea927be668ce8c1e61036d136b89636062b41f6b03949db7b9c665187860d4a42111c0326803d27720102004b1c94616b9ff9a5fbb4a0281e1e7ad6c000477363842630605074b007f7e1c25f6bdfd579a27de1286d6c027e09748a46297c7f7d1e011c047f16f83e0b7b9728664e9168c017f0d622f533d7d7e7c1e02041c7e16f7ddf3879727a5be6d68c031c7f8d234f2e1e1d1f4b037e7f041ff65e054ba0281de27ad6c141821660a585e1a191b1e142e3f0b16f855f98aa928062a7f56c163f6d2d3e7f163d3e3c4b150b182e1b7945e7a2a026fd2e56db4152e6304013d832c2f2d4b16180b3f1b791623a8a028de96b0db4170b8d2827166b090a081e173f2e1825f945fda89a2826127956c080c603f3d28210e0d0f1e087b79171ff65dfb4ba027e61e8556c0a79225f2829257b787a4b09170c7b16f83df57b97279db26ee8c097b052d236d90797a784b0a0c177916f7de0d8797285e4292e8c0b170a5a4f6c921516141e0b797b0c25f6be03579a2825ee7956c⟩, [⟨1,0x11454010101501510501404101411045500510⟩,⟨2,0x1012312012200310020223033110210131010⟩,⟨4,0x30f0b06090d080d07080d0d0100070d040500⟩,⟨8,0xef00a10073007900ff0019002100690025⟩,⟨16,0x3f0000f2be00006f1e0000cea80000f397⟩,⟨32,0xffc0f30c000000003edac63c⟩,⟨64,0x1eeeff⟩,⟨128,0x3f1dff⟩,⟨64,0x594eb5e4be2fb7fc⟩,⟨32,0xe9c0ea0d00000000b6c9c6fc⟩,⟨16,0xc0000af4c0000d20a00000f840000ec05⟩,⟨8,0xf300420018004c00fa007600cc00f900ca⟩,⟨4,0x10d0b08060e0707080901000d0b030f030b03⟩,⟨2,0x2212113031030130100111210201002312330⟩,⟨1,0x4551051555144514010414501045015455004⟩], [⟨1,0x15555454555454555554445544555455544555⟩,⟨2,0x3333333333333333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xff00ff00ff00ff00ff000000ff00ff00ff⟩,⟨16,0x3f0000ffff0000ffff000000ff0000ffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨64,0x3fffff⟩,⟨64,0xff000000003fffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨16,0x3f0000ffff0000ffff000000000000f0f0⟩,⟨8,0xff00ff00ff000000ff000000ff000f000f⟩,⟨4,0x30f000000000000000000000000000f0f0f0f⟩,⟨2,0x1212001212000012221122111211022000⟩,⟨1,0x5000101000101000001110011000100011000⟩],
    (fun | .Z => [⟨1,0x5555555555555555555555555555555555555⟩,⟨2,0x333333333333333333333333333333333333⟩] | .U => [⟨1,0x14555555555555555555555555555555555555⟩] | .W => [⟨1,0x11000000000000000000000000000000000000⟩,⟨2,0x333333333333333333333333333333333333⟩])⟩,[⟨1,0x15444444444444444444444444444444444444⟩,⟨2,0x3333333333333333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xff00ff00ff00ff00ff00ff000000ff00ff⟩,⟨16,0x3f0000ffff0000ffff0000ffff0000ffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨64,0x3fffff⟩,⟨64,0xff000000003fffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨16,0x3f0000ffff0000ffff0000ffff0000f0f0⟩,⟨8,0xff00ff0000000000ff00000000000f000f⟩,⟨4,0x30000000000000f0f0000000000000f0f0f0f⟩,⟨2,0x221111221111222211111111111111211222⟩,⟨1,0x5444444444444444444444444444444444444⟩],5,1,16⟩]

set_option maxRecDepth 65535 in
theorem good149 : Good list149 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list5 : List Packet := [
  ⟨⟨⟨5,0,2,0x01050202020100040504e1010205025ff801fe802058020c801ff000201010404040303024b000502055ff7f5ff7ea027fe0680dfc020003020303030001014b020404001ff80e0181a027fdfa80dfc030404010102020504051e030000041ff80dff81a02806067f5fc05010300040005010000e1050103039ff8020280205801f4801ff040301000205010202031e040301019ff7f6017ea02805fa7f5fc⟩, [⟨1,0x14⟩,⟨2,0x3⟩,⟨4,0x2⟩,⟨2,0x2⟩,⟨1,0x14⟩], [⟨1,0x15⟩,⟨4,0x3⟩,⟨1,0x11⟩],
    (fun | .Z => [⟨1,0x11⟩] | .U => [⟨1,0x5⟩] | .W => [⟨1,0x14⟩])⟩,[⟨1,0x15⟩,⟨4,0x3⟩,⟨1,0x11⟩],4,2,0⟩,
  ⟨⟨⟨7,2,3,0x030500020403060704061b020701049fb80e017e9fe7f5fa7de0401010100010700030002b101040507a078020080201812007d201020702060600020506044e030504019fb7f601819fe80dfa8260400040003010201060507e4000107059fb801fe802078020c801fb070205060601070003014e050603005fb80dff7e9fe80e0682604050306000105040102001b070002065fb7f5ff819fe7f6067de0406060402050403040705b10602000360780200802017f2008320104000302050605020103e4040306025fb8020280207801f4801fb⟩, [⟨1,0x54⟩,⟨2,0x31⟩,⟨4,0x2⟩,⟨2,0x21⟩,⟨1,0x50⟩], [⟨1,0x45⟩,⟨2,0x33⟩,⟨4,0xf⟩,⟨2,0x21⟩,⟨1,0x10⟩],
    (fun | .Z => [⟨1,0x55⟩,⟨2,0x33⟩] | .U => [⟨1,0x55⟩] | .W => [⟨2,0x33⟩])⟩,[⟨1,0x44⟩,⟨2,0x33⟩,⟨4,0xf⟩,⟨2,0x11⟩,⟨1,0x44⟩],4,3,0⟩,
  ⟨⟨⟨13,0,5,0x0a07050407010b0506041b0c01070120180dfb7b9fe7fdfa856040b010902030c0c0300021b0d0701072017ddff819fe81de27f6040c060509060d010407054e0a0603032017de01819fe7e61e80e040d03090b0a00060102004e0b03060620180e057b9fe806067ae0408050101020805070406b10802020520181a04832077f1e8831fb09020706010509000301b109050502201819fc83207812187d1fb030d0b0b0404020c0d0c4e01090b006017f5fb849fe805fa7ae04010b00090b0a000b0a0a1b03000d09601826017e9fe81e1e7f60402090409050908080809b1020d000b6017ea047d207811e87d1fb00000407020307020103e4000b090d60d80200801f57f200831f5070a00060a02040a0b0b1b060c0804a017f605849fe7fe068560405080b03010703090908b105040a0ca017e9fc7d2077f218831fb060c07040a0b0d0d0c0d4e070a0408a01825ff7e9fe7e5e280e040404010806060a060507e404080c0aa0d80200801f5812007d1f5⟩, [⟨1,0x1101⟩,⟨2,0x332⟩,⟨4,0x30b⟩,⟨8,0x3f⟩,⟨4,0x205⟩,⟨2,0x331⟩,⟨1,0x454⟩], [⟨1,0x1554⟩,⟨2,0x333⟩,⟨4,0x30f⟩,⟨4,0x300⟩,⟨2,0x312⟩,⟨1,0x1⟩],
    (fun | .Z => [⟨1,0x1455⟩,⟨2,0x33⟩] | .U => [⟨1,0x555⟩] | .W => [⟨1,0x1100⟩,⟨2,0x33⟩])⟩,[⟨1,0x1544⟩,⟨2,0x333⟩,⟨4,0x30f⟩,⟨2,0x311⟩,⟨1,0x44⟩],4,4,0⟩,
  ⟨⟨⟨17,0,4,0x100510020d040f0704064b1002020520b80e0581a0e7ede283e0811020801020d0d0003011e1105050220b80dfb81a0e8161e7c6080d0807100e11010a090be10d080000a0b81a04832057e1e8861ff0c000c080a00060201031e0c000808a0b7ddff7b9f67f606825f00f0b020f071010090a08e10f040b0460b819fc83205822187a1ff0e04060c0701080605074b0e0b040b60b7de017b9f680dfa7ddf0080d0d0e0907070c0d0ce1080a090f20b7e9fc7d2057e218861ff0a090a0f0005090b080ab4090f0d0a1ff832007a1ff8020080211090a0505090a02080b09b40a0d0f091ff7d200861ff80200802110b0f0c0f050c000f0e0ee10b090a0d20b7ea047d205821e87a1ff03010e0b0c0b0b030002b40111030c5ff7e9fa831f3811dc7d20501030c0c090e05010200b4030c01115ff81a067d1f3812247d20502110f0300060a1010111e02010c0360b7f6057ea0e815e27c608000c09080b03110d0c0d1e0003110160b82601849f67f5fa825f007060a040a0204040705b40607100e9ff7ea06831f37f22483205051001050f09031111104b050e0607a0b7f5fb7ea0e7ee1e83e0806070206020f0c050604b407060e109ff819fa7d1f37f1dc83205040e040c0d080e0e0f0f4b04100706a0b825ff849f680e067ddf0⟩, [⟨1,0x11001⟩,⟨2,0x3303⟩,⟨4,0xe06⟩,⟨16,0x3⟩,⟨8,0x18⟩,⟨4,0x809⟩,⟨2,0x22⟩,⟨1,0x4554⟩], [⟨1,0x15554⟩,⟨2,0x3333⟩,⟨4,0xf0f⟩,⟨8,0x3⟩,⟨8,0x3⟩,⟨4,0xf00⟩,⟨2,0x12⟩,⟨1,0x5001⟩],
    (fun | .Z => [⟨1,0x5555⟩,⟨2,0x333⟩] | .U => [⟨1,0x14555⟩] | .W => [⟨1,0x11000⟩,⟨2,0x333⟩])⟩,[⟨1,0x15444⟩,⟨2,0x3333⟩,⟨4,0xf0f⟩,⟨8,0x3⟩,⟨8,0x3⟩,⟨4,0xf00⟩,⟨2,0x211⟩,⟨1,0x5444⟩],4,8,0⟩,
  ⟨⟨⟨19,1,6,0x0c0d05040c020c0f0c0e1b110c07091ef80dfd7ea0a8261286df80e0709050312120506041b10090d0c207825fb819f27e5d680df80d0c000806010a0e0d0f1b130d09071ef7f60381a0a825ee86df80f090e040c090d0b080a1b12070c0d20780df9849f2805e27adf8100600120f00050407054e0e130b1120780e07849f27fe1e855f8120b0912090d00090a084e0f11061320782605819f281e2a7f5f81113010906100e1112104e0c06110b1ef7f5fd81a0a7de12795f813110d110013021310124e0d0b13061ef80e037ea0a7ddee795f8070e01060007010c0f0d1b06100500a077de057e9f27e62a80df805050a0f061109070406b105000e10a13802008020d7e2008620d0610100e020a101211134e070e0005a077f5f97b9f27fde2855f804000e0a0e0808020103e40405100ea0783202861fb7f1f4831ef0b1202010c030b1013114e090a0f036077ddfb7e9f281dd67f5f8090f020f1105040d0e0c1b0b03120a6077f6077b9f28061e7adf80a0a0e02030f06080b09b10a12030f613802008020d822007a20d0803100d030603010200e4080f0a12607831fe861fb8120c7d1ef00040a05100407060507e4000201082077d1fe7a1fb7f20c831ef02010110090c13030002e4010804021ef81a007d1ef802008021301020d01100b11000301e4020408011ef7ea00831ef802008021303080108070e0f0a090be4030102042077d2027a1fb811f47d1ef⟩, [⟨1,0x45111⟩,⟨2,0x31201⟩,⟨4,0x608⟩,⟨8,0x7⟩,⟨16,0xf⟩,⟨8,0x5d⟩,⟨4,0x902⟩,⟨2,0x2132⟩,⟨1,0x45111⟩], [⟨1,0x55455⟩,⟨2,0x33333⟩,⟨4,0xf00⟩,⟨8,0xf⟩,⟨8,0xff⟩,⟨4,0xf00⟩,⟨2,0x3210⟩,⟨1,0x50100⟩],
    (fun | .Z => [⟨1,0x55555⟩,⟨2,0x33333⟩] | .U => [⟨1,0x55555⟩] | .W => [⟨2,0x33333⟩])⟩,[⟨1,0x44444⟩,⟨2,0x33333⟩,⟨4,0xf00⟩,⟨8,0xf⟩,⟨16,0xf⟩,⟨8,0xff⟩,⟨4,0xf00⟩,⟨2,0x22112⟩,⟨1,0x44444⟩],4,9,0⟩,
  ⟨⟨⟨23,2,8,0x030a0508070211080b09b4111213045ed7ea0483205831e8891ff01130b07160e0b111210b413040a126057d206861f97e2248620b0212140210120f1013111e120a04136057c60387a027ee1283e1400040a0e0a0b020605071e1013120a5ed80e0584a0282e0689dfc0b16040d0f1313141715b416031505a05832067a1f9822247a20b091512100500151714164b15051603a0583e0378a02816127c6140a030d0e0d1709010200b4171605159ed819fc7d20583218891ff08050e020a060d0704064b141503169ed8260181a028361e885fc040009150a15050201031e0d080c0e1ed7f5fb7ba0282dfa89dfc060c1404060a160e0d0f4b0c0e000820580df77e9ea7f5ca825fc050810031610000a090b4b0f000e0c1ed7ddff7ea02835e2885fc070e1102050c0c0c0f0d1e0e0c08002057f5f7819ea80dca7ddfc13010e11151614030002b40102170d605831fa7a1f97e1dc8620b11170d0c10040e151614b4030d01025ed81a047d2057d1e8771ff120212110f11070003011e02010d1760583dfd78a027edee83e14100d040a0801010f0c0e1e001702015ed825ff81a027cde277dfc0c0608010209030407054b061007142057f609819ea7f636825fc0e0714070c03100506041e0714061020580e097e9ea80e367ddfc0d10120b040f041211131e040614071ed7de017ea027ce1e77dfc0f14030e05050a1615174b050710061ed7f6057ba027d606765fc17110e14040706131012b40a0b090f9ed7e9fc832057d218771ff15090b0a0314170b080a4b090f110ba057c5fd87a02815ee7c614160b0203080808090a08b40b110f09a057d1fa861f9821dc7a20b140f150c020d120d0e0c4b08090b119ed80dfb84a027d5fa765fc⟩, [⟨1,0x541544⟩,⟨2,0x333133⟩,⟨4,0xf0a08⟩,⟨8,0xb6⟩,⟨16,0xc9⟩,⟨8,0x31⟩,⟨4,0xc08⟩,⟨2,0x120130⟩,⟨1,0x14011⟩], [⟨1,0x545554⟩,⟨2,0x333333⟩,⟨4,0xf0f0f⟩,⟨8,0xff⟩,⟨8,0xf⟩,⟨4,0xf0f⟩,⟨2,0x120132⟩,⟨1,0x15001⟩],
    (fun | .Z => [⟨1,0x555555⟩,⟨2,0x333333⟩] | .U => [⟨1,0x555555⟩] | .W => [⟨2,0x333333⟩])⟩,[⟨1,0x444444⟩,⟨2,0x333333⟩,⟨4,0xf000f⟩,⟨8,0xf⟩,⟨16,0xff⟩,⟨8,0xf0⟩,⟨4,0xf00⟩,⟨2,0x112121⟩,⟨1,0x444444⟩],4,11,0⟩,
  ⟨⟨⟨29,0,12,0x1c0a051413111a080b091e1c05050a21780e0781a1a7e5d6856141d05110a050c180704064b1d0a0a0521780df981a1a81e2a7ae14190e07111100040c0f0d1e190e1010a178260584a027c5e28b5fc18101217061d08121113e118100e0ea177d1fe7a1ed7e20c861e71b011c130a010c0300024b1b170117617825fb84a0283e1e74dfc1a171307171c12151614e11a0117016177d2027a1ed821f47a1e710180c00150913191819e11007061421783202861ed7e1f4861e7120619060c0d0f040705b4111418071f384a02831ff8423c861f911070e150d1402050604b4121814061f3819f6891ff7e1f4741f913141c05081015161517e1130607181e7802068021d801dc801e714130305191709111210e1140b091a1e7801fa8021d80224801e716090f151018030b080ab4151a130b1f3849fe831ff7c1c47a1f9150b1c0116061d090a08b416131a091f381a0a891ff8220c8c1f9171a05000d05141a1b1be117090b13217831fe861ed8220c7a1e7030d0d070c16070f0c0eb4020f1b049f3832087a20b7d1d077205011b13130c04051b1a1a4b01040d0fa177de057ba0283de274dfc020f071b1307160d0e0cb4030d041b9f37d2088620b831d08920500040c1103191c0605074b001b0f0d9e77ddfd7ba1a7fe1280de407111402100a01131012b406121d009f37ea0a771ff7e20c741f9051d0b1a01030b1c1c1d4b05001112a177f6077ea1a81dd67ae140612120f071317101311b40711001d9f37b9fe7d1ff841c4861f904000a0d0d1a000201034b041d12119e78260384a1a7fdee80de40b1518070f0f0d171416b4091c160c5f37e9f6771ff821f48c1f909161a0f050211141715b40b0c151c5f37ba027d1ff7c23c7a1f90a1c01191b0e101d1d1c1e0a150c166177f5f97ea1a7e62a85614080c131c081b0e0e0d0f1e08161c155e7825fd84a1a806127f5e40f0206060d120a000301b40d1903085f3831f87a20b83230892050d03140e111506010200b40f0802195f37d1f88620b7d230772050e191c03050b191819181e0e0208036177ddfb7ba027c61e8b5fc0c081b0613081b0a090b1e0c0319025e77de037ba1a805ee7f5e4⟩, [⟨1,0x15004515⟩,⟨2,0x3200323⟩,⟨4,0x30b0b0b⟩,⟨8,0x3f0094⟩,⟨16,0x2c57⟩,⟨8,0x10019⟩,⟨4,0x10b0a0b⟩,⟨2,0x1003303⟩,⟨1,0x1011101⟩], [⟨1,0x15554455⟩,⟨2,0x3333333⟩,⟨4,0x30f0f0f⟩,⟨8,0x3f00ff⟩,⟨8,0x3f0000⟩,⟨4,0x3000000⟩,⟨2,0x2211⟩,⟨1,0x5001100⟩],
    (fun | .Z => [⟨1,0x5555555⟩,⟨2,0x333333⟩] | .U => [⟨1,0x14555555⟩] | .W => [⟨1,0x11000000⟩,⟨2,0x333333⟩])⟩,[⟨1,0x15444444⟩,⟨2,0x3333333⟩,⟨4,0x30f0f0f⟩,⟨8,0x3f00ff⟩,⟨8,0x3f0000⟩,⟨4,0x3000000⟩,⟨2,0x221111⟩,⟨1,0x5444444⟩],4,5,0⟩,
  ⟨⟨⟨31,4,13,0x1302071d02141d000301b119151b0f5ef7b9fe831f5841c48620d111b07061e0013191a18e41b0f02155fb7ea0c831e37f248832071215061a161f181714164e1a020f1b6137c60587a1680de28261c100f1d0801110f0d0e0c1b181b15025fb83e098a9fe8161289dec171e1c0c0e100b1c1f1de41e05120a9fb81a0c7d1e3812487d2071512110f0306111013114e1d0a1e05a1383dfb78a1680e1e8261c16051b0a0a0512070406b11f1e0a129ef819f6771f5821f48c20d140a000e1e1d00080b091b1c12051e9fb85603879fe8363683dec1b11180d190e01131012e4111d010d5fb819f47d1e37f1b88320719011013040305030002b1130d111d5ef81a0a771f57e20c7420d1a1d1017100a0c1f1c1e1b12110d0161383e0578a167f5e27de1c180d18191e0b1f0f0c0e4e10011d115fb855fd879fe7cdca7c5ec1f0600171a1e07040705b116171a0b9ef7ba02831f57c23c7a20d1d1a1b000b190e181b191b150b0617a137c5fb87a167f61e7de1c1e171106071a1c151614e417060b1a9fb7e9f4831e3811b87d2071c0b1c1e06011b090a084e141a17069fb83df78a9fe7edee765ec0b1c1d13031c0a1e1d1f4e0a140e049fb7c609759fe7ee12765ec090e06020c12170c0f0de409041c14a138020a8021f801c4802130a140713070c041615171b0b1c040e9fb7adfd789fe835ca83dec080408110c150d060507b1080e141c9ef83208862197f1d0831e90f10101c181b141211131b0d0918035fb7c5f7759fe815ee89dec0d181301010f151a191b4e0f0310095fb7ae03789fe7ce367c5ec0e090d161202030b080ae40e100318613801f68021f8023c802130c031614090808010200b10c1809105ef831f886219812307d1e900000509111306020103b10019130c21f80200801e97d200891e902130f1609071a111210b1010c00191ef84a027d1f58423c8620d0119051b0916191b181ab102000c131ef7e9f6891f57e1f47420d030c16150c0d020e0d0fb1031319001ef7d2087a219811d07d1e904080d021409160a090bb104161f071ef7d1f87a2197f230831e9061f13001d04091d1e1cb1050708161ef849fe7d1f57c1c47a20d05161002081710141715b10608071f1ef7ea0a891f58220c8c20d070708120f181e050604b1071f160821f80200801e983200771e9⟩, [⟨1,0x50510140⟩,⟨2,0x32120123⟩,⟨4,0xf0f0c07⟩,⟨8,0xff00cf⟩,⟨16,0xaa99⟩,⟨8,0x3b007c⟩,⟨4,0xc0c0f00⟩,⟨2,0x32120123⟩,⟨1,0x50510140⟩], [⟨1,0x54544555⟩,⟨2,0x33333333⟩,⟨4,0xf0f0f0f⟩,⟨8,0xff00ff⟩,⟨8,0xff00ff⟩,⟨2,0x12122100⟩,⟨1,0x1011000⟩],
    (fun | .Z => [⟨1,0x55555555⟩,⟨2,0x33333333⟩] | .U => [⟨1,0x55555555⟩] | .W => [⟨2,0x33333333⟩])⟩,[⟨1,0x44444444⟩,⟨2,0x33333333⟩,⟨4,0xf0f0f0f⟩,⟨8,0xff00ff⟩,⟨8,0xff⟩,⟨2,0x11111122⟩,⟨1,0x44444444⟩],4,6,0⟩,
  ⟨⟨⟨37,0,6,0x221b0a1a062422191a18e424111b111f57e9f2771e9821c48c2012311050d220125131012e4251b111b1f57b9f67d1e9841ac86201241e000921000e1c1f1de4221e17171f57ba0a7d1e97c2547a20125170017022509151614e423171e1e1f57ea0e771e97e23c7420120000d210e0607020103e4200404001f5862048c20d7f1e8831dd21041d17081f13060507e4210000041f5861fc8c20d812187d1dd1315071e0f1120171416b11507230a6017a1fa8c1fb821dc7a21f11230e1e031818232222e4170a15075f584a0a831e9842548620112071c1d2014020506044e16150a236017ae0981a16845a680e04100a0202240d04080b091b1423071561980e0b879e67de2a8b5ec17250f140f1015242524e41105130b5f5819f2891e97e1c4742011513181c010716111210b1130b250560186206741fb822247a21f1605241016150a0704061b12250b1360180e0f75a167fdca73604140b1b15241e1e090a084e1013052561983df9819e67c5be86dec1b2203130b0a03222323e41e1f020f9f581a0e891e98223c8c20119021f010f1a120003014e1d0f221fa0180df175a16806368ce041a1f101f181b191d1e1cb11f220f02a01861fa741fb7e1dc8621f180f04180a0b1d0d0e0c1b1c021f22a1983e07819e683e42795ec1f1a200601200d181b19b11a24030da017a2068c1fb7e2248621f1d030d1915160f0102001b190d1a24a017adf781a167be5a7f6041e240a240a051f252425e41b1a0d039f5849f6831e97c1ac7a2011c0d221e180f1b0f0c0e4e1803241aa1980df5879e6825d674dec0b141c041812101615174e0a100906a197c6077e9e67c64286dec09090d020b23010b080ae409061410a25802008020d7b2008f20d0a10201f24131c1211131b0b140609a197f5f5789e67ddd68b5ec08061a21160208040705b108091014a1984a04891ef7d1e8891e30f181e161403141a191b1b0d0e1c016197c5f97e9e683dbe795ec0d1c1d060a19171e1d1f4e0f01180e6197f60b789e68262a74dec0e0e01030222060c0f0de40e18011c625802008020d852007120d0c011b1b200c00030002b10c1c0e18619849fc891ef83218771e3031d222103211a1f1c1e1b02190c20a01856097ea167bda67f604010c20051009210e0d0fb101201d19a197ba04771ef831e8771e3021914202304111b181a4e031d200ca017f60f8aa16805ca8ce040020141a1e1c05212120e4000c191d9f57a1fc7420d7f218831dd0712221102170b1013114e05081621601855f77ea168465a80e0405160e201c1d0c1417151b072112086017f5f18aa167fe36736040608070b030e240a090bb1061221166197b9fc771ef7d218891e304210e161f0823202021e4041608125f57a2047420d811e87d1dd⟩, [⟨1,0x1450411010⟩,⟨2,0x323321031⟩,⟨4,0x30f0f090a⟩,⟨8,0xe600f3⟩,⟨16,0x33⟩,⟨32,0x3f⟩,⟨16,0xcff3⟩,⟨8,0x990043⟩,⟨4,0xe0d0605⟩,⟨2,0x313312032⟩,⟨1,0x105144545⟩], [⟨1,0x1555444545⟩,⟨2,0x333333333⟩,⟨4,0x30f0f0f0f⟩,⟨8,0xff00ff⟩,⟨16,0x3f⟩,⟨16,0x3f⟩,⟨8,0xff⟩,⟨4,0x30f0f0000⟩,⟨2,0x311222121⟩,⟨1,0x111010⟩],
    (fun | .Z => [⟨1,0x1455555555⟩,⟨2,0x33333333⟩] | .U => [⟨1,0x555555555⟩] | .W => [⟨1,0x1100000000⟩,⟨2,0x33333333⟩])⟩,[⟨1,0x1544444444⟩,⟨2,0x333333333⟩,⟨4,0x30f0f0f0f⟩,⟨8,0xff00ff⟩,⟨16,0x3f⟩,⟨16,0x3f⟩,⟨8,0xff⟩,⟨2,0x311111111⟩,⟨1,0x44444444⟩],4,7,0⟩,
  ⟨⟨⟨41,0,9,0x27180c041428271a191b4b271018105f37ddf17ba267ee5a83df0261006021f0129121113e1261810185f37b9f47721d7e248861e7291c1a141629071e1d1f1e291c14149f37de0f7ba26815a67c5f028140d0a1e000f161517e128141c1c9f37ba0c7721d821b87a1e724080a182609180a090b1e240303081f386e038da0e7f5ee825d825031d170320110102004b250808031f386dfd8da0e80e127ddd82012110f191201101311e1202221152237e9f87d21d7c2308c21722211c111c1000232022b4211512222178620074217802008022921221d180e1712202321b4221215212177a2008c217802008022923151c0d121924171416e1232122122237ea087d21d841d0742171b1e232412111b1c1f1de119051f275db831fe7a1e18320c89223191f1f0f121d0a1d1e1ce11b271e055db7d1fe861e17d20c772231a05191b22181e0704064b1a1e271f6238260784a0e7add68fe081827220e1a0c152726264b181f051e5f38260f84a267eda683df01f191413181f0e1b181ae11e1b0e299db832027a1e17d1f4772231d0e0c131d040b0c0f0d1e1d29191ba23825f984a0e8562a706081e1b0408200a20191a18e11f19290e9db7d202861e1831f4892231c290d0209251d2829281e1c0e1b199f3825f184a268165a7c5f013090a1c000d210b080a4b11200a265db80df97b9de82de289e20110a170c111314080b094b132609205db7de05819de7ce2a77e2012200510241c04222123e11209260a62381a088321d7c1d08c2171026201d241606262727e1100a20095f384a0c8921d7e1b8861e717011b141105160300021e160223289db80e077b9de7d61e7662015232827082123212220e115280102a23819f88321d84230742171602031709241f0003011e170128239db7ddfb819de835d68862014280705000822292829e1142302019f3849f48921d822487a1e707061c03242609040705b406071a00a177d20c861e77c2488c1f9051a1512151b0c181b194b05000607a237ddf97ba0e7ae2a8fe08060702201a0317050604b40706001aa17831f47a1e77c1b88c1f90400041a220e1c0201034b041a0706a2383e01879de7edfa83dd800041717231a080605074b001716252237c5ff789de7ee0683dd80216100e221e191417151e012504171db826057e9de8362a8862001172306270f251516141e020425161db7f5f9849de7d5e27662003252411220b102424254b031617041f37960372a0e80dee7ddd80f0d210c0227020f0c0eb40d1d0f0b6177d1f4861e7841b8741f90d0f10101614030d0e0cb40f0b0d1d6178320c7a1e784248741f90e1d20142302131f1c1e1e0e0d0b0f6237de077ba0e855d6706080c0b180a25151a090a081e0c0f1d0d62383dff879de816067c5d80824041310060d2525241e0813110c1f3795fd72a0e7f612825d80a11091b1607051310124b090c24131db825fb7e9de7cdd677e2009131c051f23281112104b0a240c111db7f607849de82e1e89e200b0c0f0a1422260e0d0f1e0b1113242237c601789de815fa7c5d8⟩, [⟨1,0x14051404041⟩,⟨2,0x3121222323⟩,⟨4,0xc0d04020b⟩,⟨8,0x3000e00dc⟩,⟨16,0x3db⟩,⟨32,0xff⟩,⟨16,0x1cf3⟩,⟨8,0x30015002b⟩,⟨4,0xc0c090201⟩,⟨2,0x1222103300⟩,⟨1,0x1504151514⟩], [⟨1,0x15554544555⟩,⟨2,0x3333333333⟩,⟨4,0xf0f0f0f0f⟩,⟨8,0x300ff00ff⟩,⟨16,0x3ff⟩,⟨16,0x3ff⟩,⟨8,0xff0000⟩,⟨4,0xf00000f0f⟩,⟨2,0x3012122010⟩,⟨1,0x14001011000⟩],
    (fun | .Z => [⟨1,0x14555555555⟩,⟨2,0x333333333⟩] | .U => [⟨1,0x5555555555⟩] | .W => [⟨1,0x11000000000⟩,⟨2,0x333333333⟩])⟩,[⟨1,0x15444444444⟩,⟨2,0x3333333333⟩,⟨4,0xf0f0f0f0f⟩,⟨8,0x300ff00ff⟩,⟨16,0x3ff⟩,⟨16,0x3ff⟩,⟨8,0xff0000⟩,⟨4,0xf00000f0f⟩,⟨2,0x3211111212⟩,⟨1,0x14444444444⟩],4,11,0⟩]

set_option maxRecDepth 65535 in
theorem good5 : Good list5 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

