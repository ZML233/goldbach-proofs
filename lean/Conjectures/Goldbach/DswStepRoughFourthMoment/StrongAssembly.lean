import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedK4Rows
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakBootstrapActual

section
-- StrongData
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauN (a H r j : ℕ) := min (4*H) (min (2*(a+H)-r) (r+H+j-a))
def win (a H t j : ℕ) : Finset ℕ := Icc (a-H+t-j) (2*(a+H)-t)
structure Datum (K : Type) [Field K] (κ : ℝ) (n : ℕ) where
  a : ℕ
  H : ℕ
  r : ℕ
  j : ℕ
  ds : Multiset ℕ
  f : K[X] → ℂ
  b : K → ℂ
  hH : 0 < H
  hHa : H ≤ a
  han : a ≤ n
  hr : 0 < r
  hr' : r ≤ 2*(a+H)
  hd : ∀ d∈ds, κ*(n:ℝ) < (d:ℝ)
  hf : ∀ p, ‖f p‖ ≤ 1
  hb : ∀ z, ‖b z‖ ≤ 1
def scaled (ψ : K→ℂ) (η : ℝ) {κ : ℝ} {n : ℕ} (D : Datum K κ n) : ℝ :=
  (Fintype.card K:ℝ)^((1-η)*(tauN D.a D.H D.r D.j:ℝ)) *
    DSWMain.K4 ψ D.f D.b D.a D.H D.ds D.r D.j
def values (ψ : K→ℂ) (κ η : ℝ) (n : ℕ) : Set ℝ :=
  insert 1 (Set.range (fun D : Datum K κ n => scaled ψ η D))
def Mstar (ψ : K→ℂ) (κ η : ℝ) (n : ℕ) : ℝ := sSup (values ψ κ η n)
def ShellBound (p : DSWSharedReal.Quad K→Prop) (ψ : K→ℂ) (κ : ℝ) : Prop :=
  ∀ η : ℝ, 0<η → η<1 → ∀ δ : ℝ, 0<δ → ∃ N : ℕ, ∀ n≥N, ∀ D : Datum K κ n,
  let t := tauN D.a D.H D.r D.j
  D.j<t → ∀ j : ℕ, D.j≤j → j<t →
    (Fintype.card K:ℝ)^((1-η)*(t:ℝ)) *
      DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j ≤
    (Fintype.card K:ℝ)^(δ*(n:ℝ))*
      (1 + Real.sqrt (Mstar ψ κ η n) + (Fintype.card K:ℝ)^(-(η*κ/2)*(n:ℝ))*Mstar ψ κ η n)

theorem tauN_cast (a H r j : ℕ) (hr : r≤2*(a+H)) :
    (tauN a H r j:ℝ) = DSWWeak.tauR a H r j := by
  unfold tauN DSWWeak.tauR
  rw [Nat.cast_min,Nat.cast_min,Nat.cast_sub hr]
  push_cast
  by_cases h:a ≤ r+H+j
  · rw [Nat.cast_sub h]
    push_cast
    have h' : (a:ℝ) ≤ r+H+j := by exact_mod_cast h
    rw [max_eq_right (by linarith : (0:ℝ)≤r+H-a+j)]
    congr 2 <;> ring
  · rw [Nat.sub_eq_zero_of_le (by omega : r+H+j≤a),Nat.cast_zero]
    have h' : (r:ℝ)+H+j≤a := by exact_mod_cast (show r+H+j≤a by omega)
    rw [max_eq_left (by linarith : (r:ℝ)+H-a+j≤0)]

theorem values_bdd (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1)
    (κ η : ℝ) (hκ : 0<κ) (hη:0<η) (hη':η<1) :
    ∃ N : ℕ, ∀ n≥N, BddAbove (values ψ κ η n) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  obtain ⟨N,hN⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ 1 hκ zero_lt_one
  refine ⟨N,fun n hn => ⟨q^((4:ℝ)*(n:ℝ))*q^(n:ℝ),?_⟩⟩
  intro x hx
  rcases (Set.mem_insert_iff.mp hx) with rfl|⟨D,rfl⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq.le (by positivity)) (Real.one_le_rpow hq.le (by positivity))
  · have ht := (hN n hn D.a D.H D.hH D.hHa D.han D.ds D.hd D.f D.b D.hf D.hb).1 D.r D.j 0 (by positivity) (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast D.hr'))
    have hd : tauN D.a D.H D.r D.j ≤ 4*n :=
      (min_le_left _ _).trans (Nat.mul_le_mul_left 4 (D.hHa.trans D.han))
    have hd' : (tauN D.a D.H D.r D.j:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hd
    unfold scaled
    apply mul_le_mul _ _ (DSWMain.K4_nonneg ..) (Real.rpow_nonneg (by exact hq.le.trans' zero_le_one) _)
    · exact Real.rpow_le_rpow_of_exponent_le hq.le (le_trans (mul_le_of_le_one_left (by positivity) (by linarith)) hd')
    · simpa only [one_mul,sub_zero] using ht

theorem scaled_le_M {ψ : K→ℂ} {κ η : ℝ} {n : ℕ} (hb : BddAbove (values ψ κ η n)) (D : Datum K κ n) :
    scaled ψ η D ≤ Mstar ψ κ η n :=
  le_csSup hb (Set.mem_insert_of_mem _ ⟨D,rfl⟩)
theorem one_le_M {ψ : K→ℂ} {κ η : ℝ} {n : ℕ} (hb : BddAbove (values ψ κ η n)) :
    1 ≤ Mstar ψ κ η n := le_csSup hb (Set.mem_insert _ _)
end DSWStrong
end
end
section
-- StrongTelescope
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem pointwise_from_shells (ψ : K→ℂ) {κ η δ : ℝ} {n : ℕ}
    (D : Datum K κ n) (hη : 0<η)
    (hbdd : BddAbove (values ψ κ η n))
    (weak1 : ∀ r j : ℕ, ∀ t : ℝ, t≤j → t≤4*(D.H:ℝ) → t≤2*((D.a:ℝ)+D.H)-r →
        DSWMain.K4 ψ D.f D.b D.a D.H D.ds r j ≤ (Fintype.card K:ℝ)^(δ*n-t))
    (weak2 : ∀ j : ℕ, ∀ t : ℝ, ∀ I : Finset ℕ, I ⊆ range (4*n+1) → t≤j → t≤4*(D.H:ℝ) →
        (∀ r ∈ I, t≤2*((D.a:ℝ)+D.H)-r) →
        ∑ r ∈ I, DSWMain.K4 ψ D.f D.b D.a D.H D.ds r j ≤ (Fintype.card K:ℝ)^(δ*n-t))
    (hs : let t := tauN D.a D.H D.r D.j
          let q : ℝ := Fintype.card K
          let m := Mstar ψ κ η n
          ∀ p ∈ ({(fun x : DSWSharedReal.Quad K => ¬DSWSharedReal.pairwise x), DSWSharedReal.pairwise} : Finset _),
          D.j<t → ∀ j : ℕ, D.j≤j → j<t →
          q^((1-η)*(t:ℝ)) * DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j
          ≤ q^(δ*n)*(1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m)) :
    scaled ψ η D ≤ (1+8*(n:ℝ))*
      ((Fintype.card K:ℝ)^(δ*n)*(1+Real.sqrt (Mstar ψ κ η n)
        +(Fintype.card K:ℝ)^(-(η*κ/2)*n)*Mstar ψ κ η n)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hqp : 0<q := by linarith
  let t := tauN D.a D.H D.r D.j
  let s := q^((1-η)*(t:ℝ))
  let m := Mstar ψ κ η n
  let E := q^(δ*n)*(1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m)
  let F := DSWMain.K4 ψ D.f D.b D.a D.H D.ds
  change s*F D.r D.j ≤ (1+8*(n:ℝ))*E
  have hsp : 0 ≤ s := Real.rpow_nonneg hqp.le _
  have hm : 0≤m := zero_le_one.trans (one_le_M hbdd)
  have oneX : 1≤1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m := by
    have := mul_nonneg (Real.rpow_nonneg hqp.le (-(η*κ/2)*(n:ℝ))) hm
    linarith [Real.sqrt_nonneg m]
  have hE : q^(δ*n)≤E := le_mul_of_one_le_right (Real.rpow_nonneg hqp.le _) oneX
  have En : 0≤E := (Real.rpow_nonneg hqp.le _).trans hE
  have h4 : t≤4*D.H := min_le_left _ _
  have h2 : t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : t≤D.r+D.H+D.j-D.a := (min_le_right _ _).trans (min_le_right _ _)
  have hR := D.hr'
  have hHa := D.hHa
  have han := D.han
  have ht4:(t:ℝ)≤4*(D.H:ℝ) := by exact_mod_cast h4
  have t2 : t+D.r ≤ 2*(D.a+D.H) := by omega
  have ht2 : (t:ℝ) ≤ 2*((D.a:ℝ)+D.H)-D.r := by
    have : (t:ℝ)+D.r ≤ 2*((D.a:ℝ)+D.H) := by exact_mod_cast t2
    linarith
  have hEnd : s*q^(δ*n-(t:ℝ)) ≤ E := by
    unfold s
    rw [←Real.rpow_add hqp]
    refine (Real.rpow_le_rpow_of_exponent_le hq.le ?_).trans hE
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg t : (0:ℝ)≤t)]
  by_cases near:t≤D.j
  · exact (mul_le_mul_of_nonneg_left (weak1 D.r D.j t (by exact_mod_cast near) ht4 ht2) hsp).trans
        (hEnd.trans (le_mul_of_one_le_left En (by exact le_add_of_nonneg_right (by positivity))))
  · have hj : D.j<t := by omega
    let I := win D.a D.H t
    have hr : D.r∈I D.j := by
      apply mem_Icc.mpr
      constructor <;> omega
    have nested : ∀ k<t-D.j, I (D.j+k) ⊆ I (D.j+(k+1)) := by
      intro k _ r h
      obtain ⟨h1,h2'⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨by omega,h2'⟩
    have winSub : I t ⊆ range (4*n+1) := by
      intro r h
      have := (mem_Icc.mp h).2
      apply mem_range.mpr;omega
    have winEnd : ∀r∈I t,(t:ℝ)≤2*((D.a:ℝ)+D.H)-r := by
      intro r h
      have := (mem_Icc.mp h).2
      have hsum : t+r ≤ 2*(D.a+D.H) := by omega
      have : (t:ℝ)+r≤2*((D.a:ℝ)+D.H) := by exact_mod_cast hsum
      linarith
    have localE (p : DSWSharedReal.Quad K→Prop)
        (hp:p∈({(fun x : DSWSharedReal.Quad K=>¬DSWSharedReal.pairwise x),DSWSharedReal.pairwise}:Finset _))
        (k:ℕ) (hk:k<t-D.j) :
        s*DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (I (D.j+k)) (D.j+k)≤E :=
      hs p hp hj (D.j+k) (by omega) (by omega)
    have step (k:ℕ) (hk:k<t-D.j) :
        ∑ r ∈ I (D.j+k), (s*F r (D.j+k)-s*F r (D.j+(k+1))) ≤ 2*E := by
      simp_rw [←mul_sub]
      rw [←Finset.mul_sum,show D.j+(k+1)=(D.j+k)+1 by omega]
      unfold F
      rw [DSWSharedReal.shell_split, mul_add]
      simpa only [two_mul] using add_le_add
        (localE (fun x => ¬DSWSharedReal.pairwise x) (by simp) k hk)
        (localE DSWSharedReal.pairwise (by simp) k hk)
    have H := DSWMain.moving_terminal (fun r j=>s*F r j)
        (fun r j=>mul_nonneg hsp (DSWMain.K4_nonneg ..)) I D.j (t-D.j) D.r hr nested
        (fun _=>2*E) step
    rw [show D.j+(t-D.j)=t by omega,←Finset.mul_sum] at H
    have he := (mul_le_mul_of_nonneg_left (weak2 t t (I t) winSub le_rfl ht4 winEnd) hsp).trans hEnd
    have hnsteps : t-D.j ≤ 4*n := by omega
    have hns : ((t-D.j:ℕ):ℝ)≤4*(n:ℝ) := by exact_mod_cast hnsteps
    refine (H.trans (add_le_add he le_rfl)).trans ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hns En]
end DSWStrong
end
end
section
-- StrongSup
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem Mstar_from_shells (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1)
    (κ η δ : ℝ) (hκ : 0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) (hgap:2*δ<η*κ/2)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    ∀ᶠ n : ℕ in atTop, Mstar ψ κ η n ≤ (Fintype.card K:ℝ)^((5*δ)*(n:ℝ)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0<q := zero_lt_one.trans hq
  obtain ⟨B,hB⟩ := values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨U,hU⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  obtain ⟨S,hS⟩ := hshared η hη hη' δ hδ
  obtain ⟨T,hT⟩ := hcop η hη hη' δ hδ
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop U,eventually_ge_atTop S,eventually_ge_atTop T,
      DSWWeak.linear_cost q δ hq hδ, DSWWeak.linear_cost q (η*κ/2-2*δ) hq (sub_pos.mpr hgap),
      eventually_ge_atTop (1:ℕ)] with n hb hu hs ht hc hg hn
  let M := Mstar ψ κ η n
  let C := q^((2*δ)*(n:ℝ))
  let u := q^(-(η*κ/2)*(n:ℝ))
  let Z := 1+Real.sqrt M+u*M
  have hM : 1≤M := one_le_M (hB n hb)
  have hm : 0≤M := zero_le_one.trans hM
  have hC : 1≤C := Real.one_le_rpow hq.le (by positivity)
  have hu0 : 0≤u := Real.rpow_nonneg hp.le _
  have hZ : 1≤Z := by
    dsimp[Z]; linarith [Real.sqrt_nonneg M,mul_nonneg hu0 hm]
  have cost : (1+8*(n:ℝ))≤q^(δ*n) := by push_cast at hc;linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hSup : M ≤ C*Z := by
    apply csSup_le (Set.insert_nonempty _ _)
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|⟨D,rfl⟩
    · exact one_le_mul_of_one_le_of_one_le hC hZ
    · have hw := hU n hu D.a D.H D.hH D.hHa D.han D.ds D.hd D.f D.b D.hf D.hb
      have hL := pointwise_from_shells ψ D hη (hB n hb) hw.1 hw.2.1 (by
        intro t q0 m p hmem
        simp only [mem_insert,mem_singleton] at hmem
        rcases hmem with rfl|rfl
        · exact hS n hs D
        · exact hT n ht D)
      change scaled ψ η D ≤ (1+8*(n:ℝ))*(q^(δ*n)*Z) at hL
      refine hL.trans ?_
      calc (1+8*(n:ℝ))*(q^(δ*n)*Z) ≤ q^(δ*n)*(q^(δ*n)*Z) :=
              mul_le_mul_of_nonneg_right cost (mul_nonneg (Real.rpow_nonneg hp.le _) (zero_le_one.trans hZ))
           _ = C*Z := by rw [←mul_assoc,←Real.rpow_add hp]; unfold C;congr 2;ring
  have hsmall : C*u≤1/2 := by
    unfold C u
    rw [←Real.rpow_add hp,show (2*δ)*(n:ℝ)+(-(η*κ/2))*n = -((η*κ/2-2*δ)*n) by ring,
      Real.rpow_neg hp.le,inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (by norm_num : (0:ℝ)<2)).mpr
    push_cast at hg
    linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hfin := Score5DSW.bootstrap_absorb M C u hm hC hsmall hSup
  have h9 : (9:ℝ)≤q^(δ*n) := by
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    push_cast at hc
    linarith
  refine hfin.trans ((mul_le_mul_of_nonneg_right h9 (sq_nonneg C)).trans_eq ?_)
  unfold C
  rw [pow_two,←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1;ring
end DSWStrong
end
end
section
-- StrongFinal
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem strong_from_two_shell_bounds (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ : ℝ) (hκ : 0<κ)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    ∀ ε:ℝ, 0<ε → ∃N:ℕ, ∀ n≥N, ∀ a H r j:ℕ, 0<H→H≤a→a≤n→0<r→
    ∀ ds:Multiset ℕ,(∀d∈ds,κ*(n:ℝ)<(d:ℝ))→∀ (f:K[X]→ℂ) (b:K→ℂ),
    (∀p,‖f p‖≤1)→(∀v,‖b v‖≤1)→
    DSWMain.K4 ψ f b a H ds r j ≤ (Fintype.card K:ℝ)^(ε*(n:ℝ)-DSWWeak.tauR a H r j) := by
  intro ε he
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0<q := zero_lt_one.trans hq
  let η := min (1/2 : ℝ) (ε/16)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have heta1 : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have heta2 : η≤ε/16 := min_le_right _ _
  let δ := min (ε/24) (η*κ/16)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hd1 : δ≤ε/24 := min_le_left _ _
  have hd2 : δ≤η*κ/16 := min_le_right _ _
  have hgap : 2*δ<η*κ/2 := by linarith [mul_pos hη hκ]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Mstar_from_shells ψ hadd hnorm hne κ η δ hκ hη heta1 hδ hgap hshared hcop)
  obtain ⟨B,hB⟩ := values_bdd ψ hadd hnorm hne κ η hκ hη heta1
  obtain ⟨U,hU⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ ε hκ he
  refine ⟨max N (max B U),?_⟩
  intro n hn a H r j hH hHa han hr ds hd f b hf hb
  have hn1 : N≤n := (le_max_left ..).trans hn
  have hn2 : B≤n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hn3 : U≤n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  by_cases hr' : r≤2*(a+H)
  · let D : Datum K κ n := ⟨a,H,r,j,ds,f,b,hH,hHa,han,hr,hr',hd,hf,hb⟩
    let t := tauN a H r j
    have hc := (scaled_le_M (hB n hn2) D).trans (hN n hn1)
    change q^((1-η)*(t:ℝ))*DSWMain.K4 ψ f b a H ds r j ≤ q^((5*δ)*(n:ℝ)) at hc
    rw [←tauN_cast a H r j hr']
    change DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ)-(t:ℝ))
    apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp ((1-η)*(t:ℝ))))
    refine hc.trans ?_
    rw [←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have ht : t≤4*n := (min_le_left _ _).trans (Nat.mul_le_mul_left 4 (hHa.trans han))
    have ht' : (t:ℝ)≤4*(n:ℝ) := by exact_mod_cast ht
    have hparam : 5*δ+4*η≤ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hparam (Nat.cast_nonneg n : (0:ℝ)≤n),
        mul_le_mul_of_nonneg_left ht' hη.le]
  · exact (hU n hn3 a H hH hHa han ds hd f b hf hb).2.2 r j (Or.inr (Or.inl (by omega)))

theorem raw_claim_from_two_shell_bounds (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ : ℝ) (hκ : 0<κ)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    Seat6Conclude.claim false ψ κ := by
  apply Seat6Conclude.claim_of_primitive
  intro ε hε
  obtain ⟨N,hN⟩ := strong_from_two_shell_bounds ψ hadd hnorm hne κ hκ hshared hcop ε hε
  refine ⟨N,?_⟩
  intro n hn a H r j hH hHa han hr ds hd f b hf hb
  have hw := hN n hn a H r j hH hHa han hr ds hd f b hf hb
  have row (u c w:K[X]) := Seat6FrozenRows.work_eq_official true ψ f b a H r ds u c w
  simp only [ite_true] at row
  simpa only [DSWMain.K4,row,Seat6Conclude.mass,Seat6GcdRow.saving,DSWWeak.tauR] using hw

def AllShell (shared : Bool) : Prop :=
  ∀ (K:Type) [Field K] [Fintype K] [DecidableEq K], ∀ψ:K→ℂ,
    (∀ x y, ψ (x+y)=ψ x*ψ y)→ (∀ x, ‖ψ x‖=1)→(∃x,ψ x≠1)→Odd (Fintype.card K)→
    ∀κ:ℝ, 0<κ → κ<1/10 →
      ShellBound (fun x=>if shared then ¬DSWSharedReal.pairwise x else DSWSharedReal.pairwise x) ψ κ

set_option maxHeartbeats 2000000 in
theorem frozen_from_two_shell_bounds (hs:AllShell true) (hc:AllShell false) : Seat6DSW.ExactOriginal := by
  intro K ff ft
  dsimp only
  intro ψ hsum hnorm hchar hodd κ ε hκ hκ' he
  classical
  letI : DecidableEq K := Classical.decEq K
  have h1 := hs K ψ hsum hnorm hchar hodd κ hκ hκ'
  have h2 := hc K ψ hsum hnorm hchar hodd κ hκ hκ'
  simp only [ite_true,Bool.false_eq_true,ite_false] at h1 h2
  obtain ⟨N,hN⟩ := raw_claim_from_two_shell_bounds ψ hsum hnorm hchar κ hκ h1 h2 ε he
  refine ⟨N,?_⟩
  intro n hn a H r j hh hha han hr ds hds f b hf hb
  have hout := hN n hn a H r j hh hha han hr ds hds f b hf hb
  simp only [Seat6Conclude.mass,Seat6FrozenRows.official,Bool.false_eq_true,false_implies,
    Seat6PrimitiveRow.dt,Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving,
    Finset.filter_true] at hout
  convert! hout using 14 <;> first | rfl | apply Subsingleton.elim
end DSWStrong
end
end
