import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.Defs
import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.TopEndsGeometry
namespace LRTop
open Finset

theorem end_one {n : ℕ} (hn : 2≤n) (w : Fin n → ℕ) (hp : ∀i,0<w i)
    (prev last : Fin n) (_next : prev.val+1=last.val) (top : ∀j,j≤last)
    (gap : n*w prev≤w last) (a b : ℝ) (apos : 0<a)
    (hlength : b-a = 2*((n:ℝ)-(last.val:ℝ)) /
      (((last.val:ℝ)+1)*((n:ℝ)+1)*(w prev:ℝ)))
    (low : ∀t∈Set.Icc a b,∀i:Fin n,i.val<last.val →
      1/((n:ℝ)+1)≤rho ((w i:ℝ)*t)) :
    ∃t : ℝ,0<t ∧ ∀i,1/((n:ℝ)+1)≤rho ((w i:ℝ)*t) := by
  have tcap : n-1≤last.val := top ⟨n-1,by omega⟩
  have last1 : last.val+1=n := by omega
  have lr : (last.val:ℝ)+1=(n:ℝ) := by exact_mod_cast last1
  have nd : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have wp : (0:ℝ)<w prev := by exact_mod_cast hp prev
  have wl : (0:ℝ)<w last := by exact_mod_cast hp last
  have dn : (0:ℝ)<(n:ℝ)+1 := by positivity
  have dpos : (0:ℝ)<(n:ℝ)*((n:ℝ)+1)*(w prev:ℝ) := by positivity
  have gr : (n:ℝ)*w prev≤w last := by exact_mod_cast gap
  have len : b-a = 2/((n:ℝ)*((n:ℝ)+1)*(w prev:ℝ)) := by
    rw [hlength,show (n:ℝ)-(last.val:ℝ)=1 by linarith,lr,mul_one]
  have width : 2*(1/((n:ℝ)+1))≤(w last:ℝ)*(b-a) := by
    rw [len,←mul_div_assoc (w last : ℝ) 2]
    apply (le_div_iff₀ dpos).mpr
    calc
      2*(1/((n:ℝ)+1))*((n:ℝ)*((n:ℝ)+1)*(w prev:ℝ))=2*((n:ℝ)*(w prev:ℝ)) := by
        field_simp
      _ ≤ (w last:ℝ)*2 := by linarith
  have half : 2*(1/((n:ℝ)+1))≤1 := by
    rw [←mul_div_assoc,div_le_iff₀ dn] <;> linarith
  obtain ⟨t,ti,hit⟩:=single_on_interval a b (1/((n:ℝ)+1)) (w last) wl (by positivity) half width
  refine ⟨t,lt_of_lt_of_le apos ti.1,?_⟩
  intro i
  by_cases e:i=last
  · subst i; exact hit
  · exact low _ ti _ (Fin.lt_def.mp (lt_of_le_of_ne (top i) e))

theorem end_three {n : ℕ} (w : Fin n→ℕ) (hw : StrictMono w) (hp : ∀ i,0<w i)
    (safe : ∀d : ℕ,0<d → d<n → ∀v : Fin d→ℕ, StrictMono v → (∀j,0<v j) →
      ∃t : ℝ,0<t ∧ ∀j,1/((d:ℝ)+1)≤rho ((v j:ℝ)*t))
    (k : ℕ) (kp : Fin n) (kp0 : 1≤k) (kn : k<n)
    (gap : (k+1)*(n+1)*w kp ≤
      2*(n-k)*((univ:Finset (Fin n)).filter (fun i=>k ≤ i.val)).gcd w)
    (a b : ℝ) (apos : 0<a)
    (hlength : b-a=2*((n:ℝ)-(k:ℝ))/(((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ)))
    (low : ∀t∈Set.Icc a b,∀i:Fin n,i.val<k → 1/((n:ℝ)+1)≤rho ((w i:ℝ)*t)) :
    ∃t : ℝ,0<t ∧ ∀i,1/((n:ℝ)+1)≤rho ((w i:ℝ)*t) := by
  let g := ((univ : Finset (Fin n)).filter (fun i=>k ≤ i.val)).gcd w
  have dvd' (j : Fin n) (hj : k≤j.val) : g∣w j := gcd_dvd (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have gp : 0<g := Nat.pos_of_dvd_of_pos (dvd' ⟨k,kn⟩ (le_refl _)) (hp _)
  have gr : (0:ℝ)<g := by exact_mod_cast gp
  have wr : (0:ℝ)<w kp := by exact_mod_cast hp kp
  have den : (0:ℝ)<((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ) := by positivity
  have grNat : (k+1)*(n+1)*w kp ≤ 2*(n-k)*g := gap
  have hcast := (Nat.cast_le (α:=ℝ)).mpr grNat
  push_cast [Nat.cast_sub kn.le] at hcast
  have wide : 1/(g:ℝ)≤b-a := by
    rw [hlength,div_le_div_iff₀ gr den,one_mul]
    exact hcast
  let e : Fin (n-k)→Fin n := fun i=>⟨k+i.val,by have:=i.isLt;omega⟩
  have ei : StrictMono e := by
    intro i j hij
    change k+i.val<k+j.val
    exact Nat.add_lt_add_left hij _
  obtain ⟨s,_,ss⟩:=safe (n-k) (by omega) (by omega) (w ∘ e) (hw.comp ei) (fun j=> hp _)
  obtain ⟨t,ht,phase⟩:=period_on_interval a b s g gp wide
  refine ⟨t,lt_of_lt_of_le apos ht.1,?_⟩
  intro j
  by_cases h : j.val<k
  · exact low t ht j h
  · let i : Fin (n-k) := ⟨j.val-k,by have:=j.isLt;omega⟩
    have eq : e i=j := Fin.ext (by change k+(j.val-k)=j.val;omega)
    have hs:=ss i
    change 1/(((n-k:ℕ):ℝ)+1)≤rho ((w (e i):ℝ)*s) at hs
    rw [eq] at hs
    have ord : 1/((n:ℝ)+1)≤1/(((n-k:ℕ):ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have le : ((n-k:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n k
      linarith
    apply le_trans ord
    unfold rho at hs ⊢
    rw [phase (w j) (dvd' _ (Nat.le_of_not_gt h))]
    exact hs
end LRTop
