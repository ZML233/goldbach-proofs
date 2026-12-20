import Conjectures.Oeis.A240088.Quaternions
import Conjectures.Oeis.A240088.Matrices
import Conjectures.Oeis.A240088.SquareFactors

-- SPDX-License-Identifier: Apache-2.0

/-! Signed permutations and the embedding of the ternary form into three squares. -/
namespace Polygonal345.Plane

def Up (n : ℕ) (z : V) : Prop := Point n z ∧ 0 < z.y

lemma Point.y_ne {n : ℕ} {z : V} (h : Point n z) (hn : ¬ Rep n) : z.y ≠ 0 := by
  intro he
  have hq := h.1
  rw [he] at hq
  exact hn (rep_binary n ⟨z.x,z.b,by simpa [Q] using hq⟩)

end Polygonal345.Plane

namespace Polygonal345.Hamilton
open Quaternion Plane

def embed (z : V) : H := vec (z.x-z.b+2*z.y) (z.x+z.b-2*z.y) (-2*z.b-2*z.y)

lemma embed_real (z : V) : (embed z).re = 0 := rfl

lemma embed_norm (z : V) : normSq (embed z) = 2 * Q z.x z.b z.y := by
  rw [embed,norm_vec,Q]
  ring

variable {n : ℕ} {a b c : ℤ} {W : H}

lemma permute (hr : W.re = 0) (hn : normSq W = 2 * (6 * (n:ℤ) + 1)) :
    ∃ g : H, ∃ a b c : ℤ, (normSq g = 1 ∨ normSq g = 2) ∧ g * W = vec a b c * g ∧
      a^2+b^2+c^2 = 2 * (6 * (n:ℤ) + 1) ∧ c % 2 = 0 := by
  obtain ⟨d,a,b,c⟩ := W
  change d = 0 at hr
  subst d
  change normSq (vec a b c) = _ at hn
  rw [norm_vec] at hn
  rcases show c % 2=0 ∨ a % 2=0 ∨ b % 2=0 by
    have := sq_mod_two a
    have := sq_mod_two b
    have := sq_mod_two c
    omega with h|h|h
  · exact ⟨1,a,b,c,Or.inl (map_one _),by rw [one_mul,mul_one]; rfl,hn,h⟩
  · refine ⟨⟨1,0,-1,0⟩,-c,b,a,Or.inr (by decide),?_,by linarith,h⟩
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec] <;> ring
  · refine ⟨⟨1,1,0,0⟩,a,-c,b,Or.inr (by decide),?_,by linarith,h⟩
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec] <;> ring

def Aligned (a b c : ℤ) : Prop := (a+b) % 3 = 2 ∧ (a-b-c) % 3 = 0

lemma signs (hn : a^2+b^2+c^2 = 2 * (6 * (n:ℤ) + 1)) :
    Aligned a b c ∨ Aligned a (-b) (-c) ∨ Aligned (-a) b (-c) ∨ Aligned (-a) (-b) c := by
  have ha := sq_mod_three a
  have hb := sq_mod_three b
  have hc := sq_mod_three c
  unfold Aligned
  have res (x : ℤ) : x % 3=0 ∨ x % 3=1 ∨ x % 3=2 := by omega
  rcases res a with h|h|h <;> rcases res b with k|k|k <;> rcases res c with l|l|l <;>
    simp only [h,k,l] at ha hb hc <;> norm_num at ha hb hc <;> omega

lemma aligned_sol (hn : a^2+b^2+c^2 = 2 * (6 * (n:ℤ) + 1)) (hc : c % 2 = 0)
    (ha : Aligned a b c) : ∃ z : V, Point n z ∧ vec a b c = embed z := by
  have ht := sq_mod_two a
  have hu := sq_mod_two b
  have hv := sq_mod_two c
  obtain ⟨h₁,h₂⟩ := ha
  let z : V := ⟨(a+b)/2, (b-a-2*c)/6, (a-b-c)/6⟩
  have he : vec a b c = embed z := by
    apply Quaternion.ext <;> simp only [vec,embed,z] <;> omega
  refine ⟨z,⟨?_,by dsimp [z]; omega⟩,he⟩
  have hl := embed_norm z
  rw [← he,norm_vec,hn] at hl
  linarith

lemma signed_sol (hn : a^2+b^2+c^2 = 2 * (6 * (n:ℤ) + 1)) (hc : c % 2 = 0) :
    ∃ g : H, ∃ z : V, normSq g = 1 ∧ Point n z ∧ g * vec a b c = embed z * g := by
  rcases signs hn with h|h|h|h
  · obtain ⟨z,hz,he⟩ := aligned_sol hn hc h
    exact ⟨1,z,map_one _,hz,by rw [one_mul,mul_one,he]⟩
  · obtain ⟨z,hz,he⟩ := aligned_sol (n := n) (by linarith) (by omega) h
    refine ⟨⟨0,1,0,0⟩,z,by decide,hz,?_⟩
    rw [← he]
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec] <;> ring
  · obtain ⟨z,hz,he⟩ := aligned_sol (n := n) (by linarith) (by omega) h
    refine ⟨⟨0,0,1,0⟩,z,by decide,hz,?_⟩
    rw [← he]
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec] <;> ring
  · obtain ⟨z,hz,he⟩ := aligned_sol (n := n) (by linarith) hc h
    refine ⟨⟨0,0,0,1⟩,z,by decide,hz,?_⟩
    rw [← he]
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec] <;> ring

lemma turn_up {z : V} (h : Point n z) (hn : ¬ Rep n) :
    ∃ g : H, ∃ v : V, (normSq g = 1 ∨ normSq g = 2) ∧ Up n v ∧ g * embed z = embed v * g := by
  rcases lt_or_gt_of_ne (h.y_ne hn) with hy|hy
  · refine ⟨⟨0,1,1,0⟩,⟨z.x,-z.b,-z.y⟩,Or.inr (by decide),⟨Sol.negY (Sol.negB h),by
      dsimp only; omega⟩,?_⟩
    apply Quaternion.ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vec,embed] <;> ring
  · exact ⟨1,z,Or.inl (map_one _),⟨h,hy⟩,by rw [one_mul,mul_one]⟩

theorem orient (hr : W.re = 0) (hw : normSq W = 2 * (6 * (n:ℤ) + 1))
    (hn : ¬ Rep n) : ∃ g : H, ∃ v : V, Small (normSq g) ∧ Up n v ∧ g * W = embed v * g := by
  obtain ⟨g,a,b,c,hg,h₁,hs,hc⟩ := permute hr hw
  obtain ⟨f,z,hf,hz,h₂⟩ := signed_sol hs hc
  obtain ⟨d,v,hd,hv,h₃⟩ := turn_up hz hn
  refine ⟨d*(f*g),v,?_,hv,?_⟩
  · rw [map_mul,map_mul,hf,one_mul]
    rcases hd with h|h <;> rcases hg with k|k <;> rw [h,k] <;> unfold Small <;> decide
  · rw [mul_assoc,mul_assoc,h₁,← mul_assoc f,h₂,mul_assoc (embed z),
      ← mul_assoc d,h₃,mul_assoc]

end Polygonal345.Hamilton

/-! Two distinct oriented points per small split prime. -/

namespace Polygonal345

theorem rep_of_not_squarefree (n : ℕ) (h : ¬ Squarefree (6 * n + 1)) : Rep n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨d,hd,hdiv⟩ := h
  exact rep_factor hd.one_lt (by simpa only [sq] using hdiv)

namespace Hamilton
open Quaternion Plane

variable {p N n : ℕ}

lemma split_big (hp : p.Prime) (hd : ¬p ∣ 24*N) : 4 < p := by
  have h₁ : p ≠ 2 := by intro h; subst p; omega
  have h₂ : p ≠ 3 := by intro h; subst p; omega
  have h₃ := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h₁)
  have := hp.two_le
  omega

lemma roots (hp : p.Prime) (hd : ¬p ∣ 24*N)
    (hs : IsSquare ((-2 * (N:ℤ) : ℤ) : ZMod p)) :
    ∃ t : Bool → ℤ, (∀ i, ¬(p:ℤ) ∣ t i ∧ (p:ℤ) ∣ t i ^2 + 2*N) ∧
      ∀ i j, (p:ℤ) ∣ t i - t j → i = j := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective r
  have hu : (p:ℤ) ∣ u^2 + 2*N := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,sq,← hr,← Int.cast_add]
    simp
  have hn : ¬(p:ℤ) ∣ u := by
    intro h
    have h' := dvd_sub hu (dvd_trans h (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
    rw [add_sub_cancel_left] at h'
    have h'' : p ∣ 2*N := by exact_mod_cast h'
    exact hd (dvd_trans h'' (show 2*N ∣ 24*N from ⟨12,by ring⟩))
  have hn' : ¬(p:ℤ) ∣ 2*u := by
    intro h
    have h₂ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_right hn
    exact small_not_dvd (split_big hp hd) (e := 2) (Or.inr (Or.inl rfl)) h₂
  refine ⟨fun i => if i then u else -u,?_,?_⟩
  · intro i
    cases i <;> simp [hn,hu]
  · intro i j h
    cases i <;> cases j
    · rfl
    · exact False.elim (hn' (dvd_neg.mp (by simpa only [show -u-u = -(2*u) by ring]
          using (show (p:ℤ) ∣ -u-u from h))))
    · exact False.elim (hn' (by rwa [show 2*u = u- -u by ring]))
    · rfl

lemma many_seed (n : ℕ) (hn : ¬Rep n) :
    ∃ v : H, v.re = 0 ∧ normSq v = 2 * (6 * (n:ℤ)+1) ∧ Squarefree (normSq v) := by
  obtain ⟨x,b,y,hq⟩ := q_seed n
  have hs : Squarefree (6*n+1) := by
    by_contra h
    exact hn (rep_of_not_squarefree n h)
  have hsf : Squarefree (2*(6*n+1)) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)),
      Nat.squarefree_two,hs⟩
  have he : normSq (embed ⟨x,b,y⟩) = 2 * (6 * (n:ℤ)+1) := by rw [embed_norm,hq]
  refine ⟨_,embed_real _,he,?_⟩
  rw [he]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    Int.squarefree_natCast.mpr hsf

lemma point_for_root {v : H} (hn : ¬ Rep n) (hv : v.re = 0)
    (hm : normSq v = 2 * (6 * (n:ℤ)+1)) (hp : p.Prime) (hl : 4 < p)
    {t : ℤ} (ht : ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2 + 2 * (↑(6*n+1:ℕ):ℤ)) :
    ∃ z : V, Up n z ∧ Carries v (embed z) p t := by
  have h := ht.2
  push_cast at h
  rw [← hm] at h
  obtain ⟨r,W,hr,hd,hw,hw',he⟩ :=
    move hp (hp.eq_two_or_odd'.resolve_left (by omega)) hv ht.1 h
  obtain ⟨g,z,hg,hz,hgz⟩ := orient hw (hw'.trans hm) hn
  exact ⟨z,hz,carries_of_move hr hd he hg hgz⟩

theorem many_points (hn : ¬Rep n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 24*(6*n+1) ∧
      IsSquare ((-2 * (↑(6*n+1:ℕ):ℤ) : ℤ) : ZMod p))
    (hu : ∀ p ∈ S, p^2 < 6*n+1) :
    ∃ f : (↥S × Bool) → V, (∀ i, Up n (f i)) ∧ Function.Injective f := by
  obtain ⟨v,hv,hm,hf⟩ := many_seed n hn
  have hp (p : ↥S) := hs p.val p.property
  have hl (p : ↥S) := split_big (hp p).1 (hp p).2.1
  choose t ht ht' using (fun p : ↥S => roots (hp p).1 (hp p).2.1 (hp p).2.2)
  choose f hF hC using (fun i : ↥S × Bool =>
    point_for_root hn hv hm (hp i.1).1 (hl i.1) (ht i.1 i.2))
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

end Hamilton
end Polygonal345
