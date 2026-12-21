import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.InitialStepsPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/InitialSteps.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Three
open Finset Equiv Law

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q f : ℝ}

theorem avg_isolated (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ ((Fintype.card V:ℝ)-a.support.card-10)*((999/1000:ℝ)/Fintype.card V)) :
    ((a.support.card:ℝ)-12)*(q*(f^2*f^2))*mass p (cell true A g) ≤
      avg p (cell true A g) (fun h => (iso a (h*a*h⁻¹)).card) := by
  have hf' : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he := avg_low p (cell true A g) (fun h => iso a (h*a*h⁻¹))
    a.support 12 (q*(f^2*f^2)) (by positivity)
  push_cast at he
  apply he
  refine ⟨fringe a A,fringe_size a hk,?_⟩
  intro x hx hex
  obtain ⟨hxa,hd⟩ := away hex
  let E := fringe a (A.image g)
  let F := a.support \ E
  have hE : E.card ≤ 12 := fringe_size a (card_image_le.trans hk)
  have h1 : a.support.card ≤ F.card + E.card := by
    have h := card_sdiff_add_card_inter a.support E
    have hu := card_le_card (show a.support ∩ E ⊆ E from inter_subset_right)
    unfold F
    omega
  have h2 := left_after F A g
  have hav : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
    have hc : (a.support.card:ℝ) ≤ (F \ A.image g).card+20 := by
      exact_mod_cast (show a.support.card ≤ (F \ A.image g).card+20 by omega)
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  refine expose hp hn (by omega) hxa true g F _ hav (by positivity) ?_
  intro z hz _ t ht he'
  obtain ⟨hz',hzE⟩ := mem_sdiff.mp hz
  refine middle_exposure hp hn hx hz' hf₀ hf₁ hf' hk ht hd ?_
  rw [show A.image t = A.image g from image_congr he']
  exact (away hzE).2

end Three

end

section

namespace Three

theorem rates (n m : ℕ) (hn : 10^16 ≤ n) (hm : 1000000 < m) (hc : 100*m ≤ 51*n) :
    let δ := (m:ℝ)/n
    let q := (99/100:ℝ)*δ
    let f : ℝ := 48/100
    (0 ≤ q ∧ q ≤ 1) ∧
    q ≤ ((m:ℝ)-20)*((999/1000:ℝ)/n) ∧
    f ≤ ((n:ℝ)-m-10)*((999/1000:ℝ)/n) ∧
    3*(4+(m:ℝ)*((m:ℝ)*((101/100:ℝ)/n))) - 2*((m:ℝ)-8)*q^2 -
      3*((m:ℝ)-12)*(q*(f^2*f^2)) ≤ (98/100:ℝ)*m := by
  intro δ q f
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (1000000:ℝ) < m := by exact_mod_cast hm
  have hc' : 100*(m:ℝ) ≤ 51*n := by exact_mod_cast hc
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hd : δ ≤ 51/100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hc']
  have hq : 0 ≤ q := by unfold q δ; positivity
  have hq' : q ≤ 1 := by unfold q; linarith only [hd]
  refine ⟨⟨hq,hq'⟩,?_,?_,?_⟩
  · unfold q δ
    rw [← mul_div_assoc,← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hp).mpr (by linarith only [hm'])
  · unfold f
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hn',hc']
  · have gain : 3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2) ≤ 97/100 := by
      have ht := sq_nonneg (q-1/2)
      unfold q at ht ⊢
      unfold f
      linarith only [hd,ht]
    have loss : 12 + 16*q^2 + 36*q*(f^2*f^2) ≤ 64 := by
      have hq2 := mul_le_mul_of_nonneg_left hq' hq
      unfold f
      linarith only [hq',hq2]
    have he : (m:ℝ)*((101/100:ℝ)/n) = (101/100)*δ := by unfold δ; ring
    rw [he]
    calc
      _ = (m:ℝ)*(3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2)) +
          (12 + 16*q^2 + 36*q*(f^2*f^2)) := by ring
      _ ≤ (m:ℝ)*(97/100) + 64 := add_le_add
        (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)) loss
      _ ≤ _ := by linarith only [hm']

theorem tiny (n m : ℕ) (hn : 10^16 ≤ n) (hm : m ≤ 1000000) :
    (m:ℝ)*((m:ℝ)*((101/100:ℝ)/n)) < 1 := by
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 1000000 := by exact_mod_cast hm
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  linarith only [hn',pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2]

end Three

end

section

namespace Three
open Finset Equiv Law
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V}

theorem avg_cube_bound (p : Prob V) (U : Finset (Perm V)) (a : Perm V) :
    avg p U (fun h => ((comm a (h*a*h⁻¹))^3).support.card) +
      avg p U (fun h => (hits a (h*a*h⁻¹).support).card) +
      avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) +
      3 * avg p U (fun h => (iso a (h*a*h⁻¹)).card) ≤
      3 * avg p U (fun h => (a.support ∩ (h*a*h⁻¹).support).card) := by
  unfold avg
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cube_bound a (h*a*h⁻¹))
  push_cast at he
  linarith only [mul_le_mul_of_nonneg_left he (p.nonneg h)]

theorem mean_cube (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    avg p (cell false A g) (fun h => ((comm a (h*a*h⁻¹))^3).support.card) ≤
      (98/100:ℝ)*a.support.card * mass p (cell false A g) := by
  have hn' : 100000000 ≤ Fintype.card V := by omega
  obtain ⟨⟨hq₀,hq₁⟩,hq,hf,hnum⟩ := rates _ _ hn hm hc
  have hk' : (A.image g).card ≤ 4 := card_image_le.trans hk
  have hI := avg_inter hp hn' hk' g⁻¹ a
  obtain ⟨h₁,h₂⟩ := avg_hits hp hn' hk g a hq₀ hq₁ hq
  have h₃ := avg_isolated hp hn' hk' g⁻¹ a hq₀ hq
    (by norm_num : (0:ℝ) ≤ 48/100) (by norm_num) hf
  rw [← cell_flip] at hI h₃
  have hnum' := mul_le_mul_of_nonneg_right hnum (mass_nn p (cell false A g))
  linarith only [avg_cube_bound p (cell false A g) a,hI,h₁,h₂,h₃,hnum']

end Three

end

section

namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

lemma avoid_rest (p : Prob V) (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (M : Finset V) (hm : M.card ≤ 1000000) (x : V) :
    ∃ h : Perm V, p.w h ≠ 0 ∧ h x = x ∧ ∀ y ∈ M, h y ∈ M → y = x := by
  let U := cell false {x} (1 : Perm V)
  let F (h : Perm V) := M.filter fun y => y ≠ x ∧ h y ∈ M
  let r := (M.card:ℝ)*((101/100:ℝ)/Fintype.card V)
  have hu : 0 < mass p U := cell_pos hp (by simp : ({x} : Finset V).card ≤ 9) false 1
  have hb : avg p U (fun h => (F h).card) ≤ ((M.card:ℝ)*r)*mass p U := by
    have he (y : V) (_ : y ∈ M) (_ : y ∉ (∅ : Finset V)) :
        prob p U (fun h => y ∈ F h) ≤ r * mass p U := by
      by_cases hy : y = x
      · have hz : prob p U (fun h => y ∈ F h) = 0 := by simp [prob,F,hy]
        rw [hz]
        exact mul_nonneg (by unfold r; positivity) hu.le
      apply upper_event hp (by omega) (by simp : ({x} : Finset V).card < 9)
        (by simpa using hy : y ∉ ({x} : Finset V)) false 1 M
      exact fun _ _ hh => (mem_filter.mp hh).2.2
    simpa only [Nat.cast_zero,zero_add] using avg_high p U F M
      (fun h => filter_subset _ M) 0 r (by unfold r; positivity) ⟨∅,le_rfl,he⟩
  obtain ⟨h,hh,hp',hc⟩ := avg_witness p U _ _ hu hb
  have hz : (F h).card = 0 := by
    have ht : (F h).card < 1 := by exact_mod_cast hc.trans_lt (tiny _ _ hn hm)
    omega
  refine ⟨h,hp',mem_cell.mp hh x (mem_singleton_self _),?_⟩
  intro y hy hy'
  by_contra hne
  exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hne,hy'⟩⟩ : 0 < (F h).card).ne' hz

theorem last_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V)
    (W : ℕ) (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1) (hm : a.support.card ≤ 1000000) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one hne))
  obtain ⟨p,hsupp,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨h,hw,hx',havoid⟩ := avoid_rest p hp hn a.support hm x
  refine ⟨_,(word_cost hs ha (hsupp h hw)).1,single_cycle _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
  ext z
  rw [mem_singleton,mem_inter,mem_conj]
  constructor
  · intro hz
    have he := havoid (h⁻¹ z) hz.2 (by simpa using hz.1)
    calc
      z = h (h⁻¹ z) := (h.apply_symm_apply z).symm
      _ = x := by rw [he,hx']
  · intro hz
    subst z
    have he : h⁻¹ x = x := by simpa only [hx'] using (show h⁻¹ (h x) = x from h.symm_apply_apply x)
    exact ⟨hx,by rwa [he]⟩

end Three

end

section

namespace Three
open WordBall Sixteen Finset Equiv Equiv.Perm LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}

lemma transfer_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle)
    (g : Perm V) (hg : g.IsThreeCycle) :
    g ∈ ball S (W + 2*(Fintype.card V)^3) := by
  have hc : IsConj a g := isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
  obtain ⟨π,rfl⟩ := isConj_iff.mp hc
  let e := (Fintype.equivFinOfCardEq (α:= ↥a.support)
    (by rw [Fintype.card_coe,h3.card_support] : Fintype.card ↥a.support = 3)).symm
  let x : Tuple V 3 := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb,hbx⟩ := nine_reach hs hn h9 (by decide : 3 ≤ 9) x (onTuple 3 π x)
  have hdis : a.Disjoint (π⁻¹*b) := by
    apply disjoint_iff_disjoint_support.mpr
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have he : b (x i) = π (x i) := DFunLike.congr_fun hbx i
    have hx : x i = y := congrArg Subtype.val hi
    rw [hx] at he
    exact (mem_support.mp h) (by simp [he])
  have ht : b*a*b⁻¹ = π*a*π⁻¹ := by
    have he := congrArg (fun f : Perm V => π*f*b⁻¹) hdis.commute.eq
    simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      using he.symm
  have hcard : Fintype.card (Tuple V 3) ≤ Fintype.card V ^ 3 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 3 => (x : Fin 3 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  rw [← ht]
  exact ball_mono (by omega) (WordBall.mul_mem (WordBall.mul_mem hb ha) (WordBall.inv_mem hs hb))

lemma pair_swaps (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ ball S (W+W) := by
  have hsame {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) :
      swap x y * swap x z ∈ ball S W := by
    by_cases hyz : y = z
    · subst z
      simpa using WordBall.one_mem S W
    exact hc _ (isThreeCycle_swap_mul_swap_same hxy hxz hyz)
  by_cases hac : a = c
  · subst c
    exact ball_mono (by omega) (hsame hab hcd)
  have heq : swap a b * swap c d = swap a b * swap a c * (swap c a * swap c d) := by
    simp [swap_comm c a, mul_assoc]
  rw [heq]
  exact WordBall.mul_mem (hsame hab hac) (hsame (Ne.symm hac) hcd)

lemma even_ball (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    (g : Perm V) (he : g ∈ alternatingGroup V) : g ∈ ball S (g.support.card * W) := by
  by_cases ho : g = 1
  · subst g
    exact WordBall.one_mem _ _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one ho))
  have hnx : x ≠ g x := (mem_support.mp hx).symm
  let b := swap x (g x) * g
  have hb : b.support.card < g.support.card := card_support_swap_mul hnx.symm
  have hob : b ≠ 1 := by
    intro h
    have hs := congrArg sign h
    rw [show b = swap x (g x) * g from rfl, map_mul, sign_swap hnx,
      mem_alternatingGroup.mp he, map_one, mul_one] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one hob))
  have hny : y ≠ b y := (mem_support.mp hy).symm
  let c := swap y (b y) * b
  have hcs : c.support.card < b.support.card := card_support_swap_mul hny.symm
  have hce : c ∈ alternatingGroup V := by
    change swap y (b y) * (swap x (g x) * g) ∈ alternatingGroup V
    rw [← mul_assoc]
    exact (alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
      ⟨_,_,hny,rfl⟩ ⟨_,_,hnx,rfl⟩) he
  have hrec := even_ball hc c hce
  have hp := WordBall.mul_mem (pair_swaps hc hnx hny) hrec
  rw [show swap x (g x) * swap y (b y) * c = g by
    dsimp only [c,b]; simp [mul_assoc]] at hp
  apply ball_mono _ hp
  have hl : 2+c.support.card ≤ g.support.card := by omega
  simpa only [Nat.add_mul,two_mul] using Nat.mul_le_mul_right W hl
termination_by g.support.card
decreasing_by exact hcs.trans hb

theorem cover_from_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S ((Fintype.card V)^2 * (W + 2*(Fintype.card V)^3)) := by
  intro g hg
  have hgc := even_ball (transfer_cycle hs h9 hn a ha h3) g hg
  refine ball_mono (Nat.mul_le_mul_right _ ((card_le_univ g.support).trans ?_)) hgc
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (by omega)

end Three

end

section

namespace Three
open WordBall Sixteen Equiv Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

lemma shrink_cost (W A m k : ℕ) (hk : 100*k ≤ 98*m) :
    12*(12*(W+A)+A)*k^256 ≤ 12*(W+A)*m^256 := by
  have hu : 13*k^256 ≤ m^256 := by
    have h := Nat.pow_le_pow_left hk 256
    rw [mul_pow,mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (100:ℕ)^256)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left 13 h).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 13*98^256 ≤ 100^256)
  calc
    _ ≤ 12*(13*(W+A))*k^256 := Nat.mul_le_mul_right _ (by omega)
    _ = 12*(W+A)*(13*k^256) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

lemma final_cost (n W m : ℕ) (hn : 10^16 ≤ n) (hw : 1 ≤ W) (hm : m ≤ n) :
    n^2 * (12*(W+n^60)*m^256 + 2*n^3) ≤ W*n^400 := by
  have hn1 : 1 ≤ n := by omega
  have h0 : W+n^60 ≤ 2*(W*n^60) := by
    have h1 := Nat.le_mul_of_pos_right W (one_le_pow₀ hn1 : 1 ≤ n^60)
    have h2 := Nat.le_mul_of_pos_left (n^60) hw
    omega
  have h1 : n^3 ≤ W*n^60*n^256 := by
    have he := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 3 ≤ 60)
    exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
      (Nat.le_mul_of_pos_right _ (one_le_pow₀ hn1)))
  have h2 : 26 ≤ n^82 := by
    exact (show 26 ≤ n by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 82))
  calc
    _ ≤ n^2 * (12*(2*(W*n^60))*n^256 + 2*(W*n^60*n^256)) := by gcongr
    _ = (W*n^318)*26 := by ring
    _ ≤ (W*n^318)*n^82 := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [mul_assoc,← pow_add]

theorem iterate_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V)
    (step : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W →
      1000000 < a.support.card → 100*a.support.card ≤ 51*Fintype.card V →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
        100*b.support.card ≤ 98*a.support.card)
    (last : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W → a ≠ 1 → a.support.card ≤ 1000000 →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle)
    (W : ℕ) (hw : 1 ≤ W) (a : Perm V) (ha : a ∈ ball S W)
    (hne : a ≠ 1) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) := by
  let n := Fintype.card V
  have reduce (m : ℕ) (R : ℕ) (b : Perm V) (hb : b ∈ ball S R)
      (he : b ≠ 1) (hl : b.support.card = m) (hu : 100*m ≤ 51*n) :
      ∃ t ∈ ball S (12*(R+n^60)*m^256), t.IsThreeCycle := by
    induction m using Nat.strong_induction_on generalizing R b
    rename_i m ih
    by_cases hsmall : m ≤ 1000000
    · obtain ⟨t,ht,ht3⟩ := last R b hb he (hl.le.trans hsmall)
      have hm : 1 ≤ m := by
        have h := Perm.one_lt_card_support_of_ne_one he
        omega
      exact ⟨t,ball_mono (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht,ht3⟩
    · obtain ⟨u,hU,hu',hsu⟩ := step R b hb (by omega) (by rw [hl]; exact hu)
      rw [hl] at hsu
      obtain ⟨t,ht,ht3⟩ := ih u.support.card (by omega) _ u hU hu' rfl (by omega)
      exact ⟨t,ball_mono (shrink_cost R (n^60) m _ hsu) ht,ht3⟩
  obtain ⟨t,ht,ht3⟩ := reduce _ W a ha hne rfl hc
  intro g hg
  have hcov := cover_from_cycle hs h9 (by omega) t ht ht3 g hg
  exact ball_mono (final_cost (Fintype.card V) W _ hn hw (card_le_univ a.support)) hcov

end Three

end

section

namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

theorem shrinking_conjugator (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V) (a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ h ∈ ball S ((Fintype.card V)^60),
      (comm a (h*a*h⁻¹))^3 ≠ 1 ∧
      100*((comm a (h*a*h⁻¹))^3).support.card ≤ 98*a.support.card := by
  obtain ⟨p,hpS,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨A,g,hA,hkeep⟩ := pin_nontrivial a (by omega) hc
  have hu := cell_pos (p:=p) hp (A:=A) (by omega) false g
  obtain ⟨h,hh,hp',hsize⟩ := avg_witness p _ _ _ hu (mean_cube hp hn hA g a hm hc)
  refine ⟨h,hpS h hp',hkeep h (mem_cell.mp hh),?_⟩
  exact_mod_cast (show 100*(((comm a (h*a*h⁻¹))^3).support.card:ℝ) ≤
    98*(a.support.card:ℝ) by linarith only [hsize])

theorem reduce_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (a : Perm V) (ha : a ∈ ball S W)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
      100*b.support.card ≤ 98*a.support.card := by
  obtain ⟨h,hh,hne,hsize⟩ := shrinking_conjugator hs h9 hn a hm hc
  exact ⟨_,(word_cost hs ha hh).2,hne,hsize⟩

end Three

namespace WordBall
open Sixteen Three Finset Equiv
universe u

theorem proposition_three {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (hw : 1 ≤ W)
    (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1)
    (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) :=
  iterate_support hs h9 hn (reduce_support hs h9 hn) (last_cycle hs h9 hn)
    W hw a ha hne hc

end WordBall

end

section

namespace Five
open Finset WordBall LowDegree Law BabaiDiameter.Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}

def bit {X : Type*} [DecidableEq X] (E : Finset X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0

def changeSum (E : Finset (Tuple V k)) (g : Equiv.Perm V) : ℝ :=
  ∑ x, |bit E x - bit E (onTuple k g x)|

def boundary (p : Prob V) (E : Finset (Tuple V k)) : ℝ := p.E (changeSum E)

def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ ε

def Strong (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Close p j ((Fintype.card V:ℝ)^(-100:ℝ))

def Separated (p : Prob V) : Prop :=
  ∀ a b : Equiv.Perm V, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    5 * (univ.filter (fun x => a x = b x)).card < 3 * Fintype.card V

def ballLaw (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card:ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    have he : ((ball S W).card:ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩)).ne'
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he]

end
end Five

end

section

namespace Five
open Finset LowDegree Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

def part (p : Prob V) (x y : Tuple V j) (f : Equiv.Perm V → ℝ) :=
  ∑ g, if onTuple j g x = y then p.w g * f g else 0

end
end Five

end

section

namespace Five
open Finset WordBall LowDegree Law BabaiDiameter.Complement Eleven InvariantEntries
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

def sectionAt (E : Finset (Tuple V (j+s))) (x : Tuple V j) :=
  univ.filter fun z : Tuple ↥(outside x) s => complete x z ∈ E

def loss (E : Finset (Tuple V (j+s))) (x : Tuple V j) (g : Equiv.Perm V) :=
  ∑ z : Tuple ↥(outside x) s,
    |bit E (complete x z) - bit E (onTuple (j+s) g (complete x z))|

end
end Five

end

section

namespace Five
open Finset WordBall Law LowDegree BabaiDiameter.Complement InvariantEntries Eleven

variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

def Anchored (p : Prob V) (x : Tuple V j) (h : Equiv.Perm V)
    (w : Prob ↥(outside x)) : Prop :=
  ∀ F : Equiv.Perm ↥(outside x) → ℝ,
    w.E F * p.imageMass x (onTuple j h x) =
      ∑ g, if onTuple j g x = onTuple j h x then
        p.w g * F (RestrictedQuotient.perm x 1 g h) else 0

variable {x : Tuple V j} {h : Equiv.Perm V} {w : Prob ↥(outside x)} {p : Prob V}

variable {S : Finset (Equiv.Perm V)} {W : ℕ}

end Five

end

section

namespace Five
open Finset WordBall LowDegree Law BabaiDiameter.Complement Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

def blend (p q : Prob V) : Prob V where
  w g := (p.w g + q.w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg _) (q.nonneg _)) (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,q.total]; norm_num

lemma blend_support {S : Finset (Equiv.Perm V)} {p q : Prob V} {W : ℕ}
    (hp : p.Supported S W) (hq : q.Supported S W) : (blend p q).Supported S W := by
  intro g hg
  by_cases he : p.w g = 0
  · refine hq g (fun h => hg ?_)
    simp [blend,he,h]
  · exact hp g he

lemma blend_boundary (p q : Prob V) (E : Finset (Tuple V s)) :
    boundary p E + boundary q E = 2*boundary (blend p q) E := by
  unfold boundary Prob.E
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change p.w g * _ + q.w g * _ = 2*((p.w g+q.w g)/2 * _)
  ring

lemma boundary_nonneg (p : Prob V) (E : Finset (Tuple V s)) : 0 ≤ boundary p E :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (sum_nonneg fun _ _ => abs_nonneg _)

end
end Five

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Five
open WordBall Law LowDegree Sixteen Finset

lemma inverse_decay (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2) * K ≤ (n:ℝ)^(-100:ℝ) := by
  let L := Real.log n
  change 100000000 ≤ L at hL
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    unfold L at hL
    rw [hz,Real.log_zero] at hL
    norm_num at hL
  have hp : 1 ≤ L := by linarith only [hL]
  have h₄ : L ≤ L^4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  have h₅ : 100000000*L^4 ≤ L^5 := by
    rw [show L^5 = L*L^4 by ring]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hlg := Real.log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le (α:=ℝ) |>.mpr hK')
  rw [Nat.cast_pow,Real.log_pow] at hlg
  have hkl : Real.log K ≤ (L^3+1)*L := hlg.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hp]))
  rw [Real.rpow_def_of_pos hn, ← Real.exp_log (Nat.cast_pos (α:=ℝ) |>.mpr hK),
    ← Real.exp_add,Real.exp_le_exp]
  change -L^5/2 + Real.log K ≤ L * -100
  linarith only [hkl,h₄,h₅,hp]

lemma tuple_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu

lemma amp_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    2 * ⌈L^5⌉₊ * (W+W) ≤ ⌊(W:ℝ)*L^10⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : 8 ≤ L^5 :=
    le_trans (by linarith only [hL] : 8 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have hc : (⌈L^5⌉₊ : ℝ) ≤ 2*L^5 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^5)).le.trans (by linarith only [hu])
  apply Nat.le_floor
  push_cast
  calc
    _ = (W:ℝ)*(4*⌈L^5⌉₊) := by ring
    _ ≤ (W:ℝ)*(L^5*L^5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by linarith only [hc] : 4*(⌈L^5⌉₊:ℝ) ≤ 8*L^5).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by rw [← pow_add]

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

theorem amplify_five (hs : ∀ g∈S, g⁻¹∈S) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3) (hkn : k ≤ Fintype.card V)
    (h : Mix S W k) :
    ∃ p : Prob V, p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊ ∧ Strong p k := by
  let n := Fintype.card V
  let L := Real.log n
  let t := ⌈L^5⌉₊
  have hL' : 100000000 ≤ L := hL
  have ht : L^5 ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : 1 ≤ t := by
    exact_mod_cast ((one_le_pow₀ (by linarith only [hL'] : 1 ≤ L) (n:=5)).trans ht)
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p hkn hm)
    (by norm_num) (hp.thenP hp) t ht'
  refine ⟨u,fun g hg => ball_mono (amp_radius L hL W) (hsupp g hg), fun j hj x y => ?_⟩
  let K := Fintype.card (Tuple V j)
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨x⟩
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hj' : (j:ℝ) ≤ L^3+1 :=
    (Nat.cast_le.mpr hj).trans (le_trans hk (by change L^3 ≤ _; linarith))
  have he : (1/2:ℝ)^t/2 ≤ Real.exp (-L^5/2) := by
    calc
      _ ≤ (1/2:ℝ)^t := by linarith only [show 0 ≤ (1/2:ℝ)^t by positivity]
      _ ≤ Real.exp (-1/2)^t :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [ht]
  have herr := (hu.mono hj hkn).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_left (herr.trans he) hK'.le).trans
    (by rw [mul_comm]; exact inverse_decay n K j hL hj' hK (tuple_bound V j) :
      (K:ℝ)*Real.exp (-L^5/2) ≤ (n:ℝ)^(-100:ℝ))
  rw [← abs_of_pos hK', ← abs_mul,mul_sub,mul_one_div,abs_of_pos hK',div_self hK'.ne'] at hb
  exact hb

end Five

end

section

namespace Five
open Finset LowDegree Law
noncomputable section

lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

def energy (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, (f x - f (onTuple k g x))^2

lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp

theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt

lemma young_square (φ a b : ℝ) :
    φ * |a^2-b^2| ≤ 2*(a-b)^2 + (φ^2/4)*(a^2+b^2) := by
  rcases le_total 0 (a^2-b^2) with h | h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (4*(a-b)-φ*(a+b)),sq_nonneg (φ*(a-b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (4*(a-b)+φ*(a+b)),sq_nonneg (φ*(a-b))]

lemma weighted (p : Prob V) {a b : Equiv.Perm V → ℝ} (h : ∀ g, a g ≤ b g) :
    p.E a ≤ p.E b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

lemma linear (p : Prob V) (a b : Equiv.Perm V → ℝ) :
    p.E (fun g => a g + b g) = p.E a + p.E b := by
  simp only [Prob.E,mul_add,sum_add_distrib]

lemma supported_gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  have hs' : univ.filter (fun x => 0 < (f x)^2) = univ.filter (fun x => 0 < f x) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => lt_of_le_of_ne (hf x) (fun he => by rw [← he] at h; norm_num at h),
      fun h => pow_pos h _⟩
  have h := coarea p φ hb (fun x => (f x)^2) (fun x => sq_nonneg _) (by rwa [hs'])
  have hstep (g : Equiv.Perm V) :
      φ*(∑ x, |(f x)^2-(f (onTuple k g x))^2|) ≤
        2*(∑ x, (f x-f (onTuple k g x))^2) + φ^2/2*(∑ x, (f x)^2) := by
    have hu := sum_le_sum (s:=univ) fun x _ => young_square φ (f x) (f (onTuple k g x))
    have he : (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
      Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,he] at hu
    linarith only [hu]
  have hupper := weighted p hstep
  rw [Prob.E_mul,linear,Prob.E_mul,Prob.E_const] at hupper
  unfold variation at h
  unfold energy
  linarith only [hupper,mul_le_mul_of_nonneg_left h hφ.le]

lemma split_energy (a b m : ℝ) :
    (max (a-m) 0-max (b-m) 0)^2 + (max (m-a) 0-max (m-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    exact le_of_eq (by ring)

theorem poincare (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  obtain ⟨m,hu,hv⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu' := supported_gap p φ hφ hb u (fun _ => le_max_right _ _)
    (by simpa [u,lt_max_iff] using hu)
  have hv' := supported_gap p φ hφ hb v (fun _ => le_max_right _ _)
    (by simpa [v,lt_max_iff] using hv)
  have hm : (∑ x, (f x)^2) ≤ (∑ x, (u x)^2) + (∑ x, (v x)^2) := by
    have he (x : Tuple V k) : (u x)^2 + (v x)^2 = (f x)^2-2*m*f x+m^2 := by
      unfold u v
      rcases le_total (f x) m with h | h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        ring
    rw [← sum_add_distrib]
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have he : energy p u + energy p v ≤ energy p f := by
    unfold energy
    rw [← linear]
    apply weighted
    intro g
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => split_energy (f x) (f (onTuple k g x)) m
  linarith only [hu',hv',he,mul_le_mul_of_nonneg_left hm (sq_nonneg φ)]

lemma lazy_entry (p : Prob V) (a : ℝ) (G : Equiv.Perm V → ℝ) :
    4*((a+p.E G)/2)^2 + p.E (fun g => (a-G g)^2) ≤
      2*a^2+2*p.E (fun g => (G g)^2) := by
  let m := p.E G
  have h (g : Equiv.Perm V) :
      4*((a+m)/2)^2 + (a-G g)^2 + 2*(a+m)*(G g-m) ≤
      2*a^2+2*(G g)^2 := by
    linarith only [sq_nonneg (G g-m)]
  have hu := weighted p h
  rw [linear,linear,Prob.E_const,Prob.E_mul,Prob.E_sub,Prob.E_const,
    linear,Prob.E_const,Prob.E_mul] at hu
  unfold m at hu
  rwa [sub_self,mul_zero,add_zero] at hu

lemma sum_expected {X : Type*} [Fintype X] (p : Prob V)
    (f : X → Equiv.Perm V → ℝ) :
    (∑ x, p.E (fun g => f x g)) = p.E (fun g => ∑ x, f x g) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]

theorem gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
      (1-φ^2/100)*(∑ x, (f x)^2) := by
  have h := sum_le_sum (s:=univ) fun x _ =>
    lazy_entry p (f x) (fun g => f (onTuple k g x))
  have hi (g : Equiv.Perm V) :
      (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
    Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_expected,sum_expected] at h
  simp only [hi,Prob.E_const] at h
  have he := poincare p φ hφ hb f hf
  unfold energy at he
  have hp : 0 ≤ φ^2 * (∑ x, (f x)^2) :=
    mul_nonneg (sq_nonneg φ) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h,he,hp]

end
end Five

end

section

namespace Five
open Finset LowDegree WordBall Law Sixteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W R k : ℕ} {p : Prob V}

def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g)/2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,(StepBridge.ident V).total]; norm_num

lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause,StepBridge.ident,he,hw])

lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f)/2 := by
  simp only [Prob.E,pause,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [StepBridge.ident,ite_mul,add_comm]

def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))

lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum,Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul,p.total,one_mul]

lemma iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤ c * ∑ x, (f x)^2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t*R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x)^2) ≤ c^t * ∑ x, (f x)^2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move,Prob.E,StepBridge.ident,ite_mul,onTuple_one]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨(pause p).thenP u,(pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x)))/2 := by
      simp only [move,Prob.E_thenP,pause_mean,onTuple_mul,onTuple_one]
    simp only [he']
    rw [pow_succ',mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)

lemma test_singleton (p : Prob V) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ r * ∑ x, (f x)^2)
    (x y : Tuple V k)
    (hr' : r ≤ (1/(2*(Fintype.card (Tuple V k):ℝ)))^2) :
    1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y := by
  let K : ℝ := Fintype.card (Tuple V k)
  have hK : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  let b : Tuple V k → ℝ := fun z => if z = y then 1 else 0
  let f : Tuple V k → ℝ := fun z => b z - 1/K
  have hb : ∑ z, b z = 1 := by simp [b]
  have hb' : ∑ z, b z ^ 2 = 1 := by simp [b,ite_pow]
  have hf : ∑ z, f z = 0 := by
    unfold f
    rw [sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
    change 1 - K * (1/K) = 0
    field_simp
    ring
  have hsq : (∑ z, f z ^ 2) ≤ 1 := by
    simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
      sum_const,card_univ,nsmul_eq_mul]
    change 1-2*1*(1/K)+K*(1/K)^2 ≤ 1
    field_simp
    linarith
  have hu := (single_le_sum (s:=univ) (f:=fun z => (move p f z)^2)
    (fun z _ => sq_nonneg _) (mem_univ x)).trans
      ((he f hf).trans ((mul_le_of_le_one_right hr hsq).trans hr'))
  have hp : move p f x = p.imageMass x y - 1/K := by
    unfold move f b
    rw [Prob.E_sub,Prob.E_const,Ten.image_indicator]
  rw [hp] at hu
  change 1/(2*K) ≤ p.imageMass x y
  change (p.imageMass x y-1/K)^2 ≤ (1/(2*K))^2 at hu
  have hv := (sq_le_sq.mp hu).trans_eq (abs_of_pos (by positivity : 0 < 1/(2*K)))
  have hl := (abs_le.mp hv).1
  rw [show 1/(2*K) = (1/K)/2 by ring] at hl ⊢
  linarith only [hl]

lemma rate (L : ℝ) (hL : 100000000 ≤ L) :
    let c := 1-(L^120)⁻¹ ^ 2 /100
    0 ≤ c ∧ c^⌈L^250⌉₊ ≤ Real.exp (-L^5/2)^2 := by
  intro c
  have hp : 1 ≤ L := by linarith only [hL]
  have hpos : 0 < L := by linarith only [hp]
  have he : c = 1 - 1/(100*L^240) := by
    unfold c
    rw [inv_pow,← pow_mul]
    ring
  rw [he]
  have hbig : 1 ≤ 100*L^240 := by
    linarith only [one_le_pow₀ hp (n:=240)]
  have hc : 0 ≤ 1-1/(100*L^240) := by
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbig)
  refine ⟨hc,?_⟩
  have h₁ : 100 ≤ L^5 :=
    le_trans (by linarith only [hL] : 100 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have h₂ : L^5*(100*L^240) ≤ (⌈L^250⌉₊:ℝ) := by
    calc
      _ ≤ L^5*(L^5*L^240) := by gcongr
      _ = L^250 := by ring
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(1/(100*L^240)))^⌈L^250⌉₊ := by
      apply pow_le_pow_left₀ hc
      linarith only [Real.add_one_le_exp (-(1/(100*L^240)))]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,mul_neg,mul_one_div]
      linarith only [(le_div_iff₀ (by positivity : 0 < 100*L^240)).mpr h₂]

lemma final_error (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2)^2 ≤ (1/(2*(K:ℝ)))^2 := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg n),Real.log_zero] at hL
    norm_num at hL
  have hsmall : (n:ℝ)^(-100:ℝ) ≤ 1/2 := by
    rw [Real.rpow_def_of_pos hn]
    have h : 2 ≤ Real.exp (Real.log n * 100) := by
      linarith only [Real.add_one_le_exp (Real.log n * 100),hL]
    rw [mul_neg,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ (by positivity)]
  linarith only [(inverse_decay n K k hL hk hK hK').trans hsmall]

set_option maxRecDepth 8192 in
lemma walk_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    ⌈L^250⌉₊ * ⌊(W:ℝ)*L^10⌋₊ ≤ ⌊(W:ℝ)*L^300⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : (⌈L^250⌉₊:ℝ) ≤ 2*L^250 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^250)).le.trans
      (by linarith only [one_le_pow₀ hp (n:=250)])
  have h₂ : 2 ≤ L^40 :=
    le_trans (by linarith only [hL] : 2 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 40))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*L^250)*((W:ℝ)*L^10) :=
      mul_le_mul hu (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (L^40*L^250)*((W:ℝ)*L^10) := by gcongr
    _ = _ := by ring

theorem walk_mix (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3 + 1)
    (hp : p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
        (1-((Real.log (Fintype.card V))^120)⁻¹ ^ 2 /100) * (∑ x, (f x)^2)) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ k := by
  let L := Real.log (Fintype.card V)
  obtain ⟨hc,he⟩ := rate L hL
  obtain ⟨u,hu,hstep⟩ := iterate_walk p hp _ hc hgap ⌈L^250⌉₊
  refine ⟨u,fun g hg => ball_mono (walk_radius L hL W) (hu g hg),fun x y => ?_⟩
  exact test_singleton u _ (pow_nonneg hc _) hstep x y
    (he.trans (final_error _ _ _ hL hk (Fintype.card_pos_iff.mpr ⟨x⟩) (tuple_bound V k)))

end
end Five

end

section

namespace Five
open Finset WordBall LowDegree Law BabaiDiameter.Complement
noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {j W N₀ C : ℕ}
  {S : Finset (Equiv.Perm V)}

def RelationData (E : Finset (Tuple V 7)) (σ ν : Prob V) : Prop :=
  let N := Fintype.card V
  0 < E.card ∧ 100*E.card ≤ 51*Fintype.card (Tuple V 7) ∧
    Close σ 6 ((N:ℝ)^(-50:ℝ)) ∧
    boundary σ E ≤ (Real.log N)^(-50:ℝ)*E.card ∧
    boundary ν E ≤ (Real.log N)^(-50:ℝ)*E.card ∧ Separated ν

def SevenPointBound (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν →
      ∃ h, (Fintype.card X:ℝ)^(-(C:ℝ)*Real.log (Fintype.card X)) ≤ ν.w h

lemma n_of_log (n : ℕ) (hL : 100000000 ≤ Real.log n) : 100000000 ≤ n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Sixteen.two_le n hL))
  exact_mod_cast (show (100000000:ℝ) ≤ n by linarith only [hL,Real.log_le_sub_one_of_pos hn])

end
end Five

end

section

universe u

namespace Sixteen
open WordBall LowDegree

def ShortExtension (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k:ℝ) ≤ Real.log (Fintype.card V)^3 →
      (k:ℝ) < 32000*Real.log (Fintype.card V) →
      (k:ℝ) + M*Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2*W) →
      Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1)

end Sixteen

namespace WordBall
open Sixteen Five

end WordBall

end

section

namespace Five
open Finset WordBall LowDegree Law

variable {V : Type*} [Fintype V] [DecidableEq V]

def mistakes (g : Equiv.Perm V) (d : V → V) : ℕ :=
  (univ.filter (fun y => d y ≠ g⁻¹ y)).card

end Five

end

section

namespace Five
open Finset Law
variable {V : Type*} [Fintype V] [DecidableEq V] {ν : Prob V} {m : ℕ}

theorem unique_recovery (hs : Separated ν) {g h : Equiv.Perm V}
    (hg : ν.w g ≠ 0) (hh : ν.w h ≠ 0) (d : V → V)
    (hg' : 5 * mistakes g d ≤ Fintype.card V)
    (hh' : 5 * mistakes h d ≤ Fintype.card V) : g = h := by
  by_contra hne
  have ha := hs g h hg hh hne
  have hc : (univ.filter (fun x => ¬ g x = h x)).card ≤ mistakes g d + mistakes h d := by
    unfold mistakes
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn g ?_ g.injective.injOn
    intro x hx
    apply mem_union.mpr
    by_cases hx' : d (g x) = g⁻¹ (g x)
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro hd
      have he : h.symm (g x) = x := hd.symm.trans (hx'.trans (g.symm_apply_apply x))
      exact (mem_filter.mp hx).2 ((h.apply_symm_apply (g x)).symm.trans (congrArg h he))
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hx'⟩)
  have hu := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => g x = h x)
  rw [card_univ] at hu
  omega

theorem half_recovered (hn : 0 < Fintype.card V) (e : Equiv.Perm V → ℕ)
    (he : ν.E (fun g => (e g:ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    1/2 ≤ ∑ g ∈ univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V), ν.w g := by
  let n := Fintype.card V
  have h (g : Equiv.Perm V) :
      ν.w g * (n:ℝ) ≤ (if ν.w g ≠ 0 ∧ 5 * e g ≤ n then ν.w g else 0) * (n:ℝ) +
        5 * (ν.w g * (e g:ℝ)) := by
    split
    · exact le_add_of_nonneg_right (by have := ν.nonneg g; positivity)
    · rename_i h
      by_cases hz : ν.w g = 0
      · simp [hz]
      have hb : (n:ℝ) ≤ 5 * (e g:ℝ) := by
        exact_mod_cast (le_of_not_ge (fun h' => h ⟨hz,h'⟩))
      linarith only [mul_le_mul_of_nonneg_left hb (ν.nonneg g)]
  have hu := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,ν.total,one_mul,← sum_filter] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card V)
  unfold Prob.E at he
  unfold n at hu
  linarith only [hu,he]

theorem count_labels (hn : 0 < Fintype.card V) (hs : Separated ν) (P : Fin m → V)
    (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, 1/2 ≤ (Fintype.card V:ℝ)^m * ν.w g := by
  let e := fun g : Equiv.Perm V => mistakes g (d (g ∘ P))
  let G := univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V)
  have hc : G.card ≤ (univ : Finset (Fin m → V)).card := by
    refine card_le_card_of_injOn (fun g : Equiv.Perm V => g ∘ P) (fun _ _ => mem_univ _) ?_
    intro g hg h hh hEq
    obtain ⟨hg₀,hg'⟩ := (mem_filter.mp hg).2
    obtain ⟨hh₀,hh'⟩ := (mem_filter.mp hh).2
    apply unique_recovery hs hg₀ hh₀ (d (g ∘ P)) hg'
    change g ∘ P = h ∘ P at hEq
    rw [hEq]
    exact hh'
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  obtain ⟨g,_,hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm V)) ν.w univ_nonempty
  refine ⟨g,(half_recovered hn e he).trans ?_⟩
  calc
    (∑ h ∈ G, ν.w h) ≤ ∑ _h ∈ G, ν.w g := sum_le_sum fun h _ => hmax h (mem_univ h)
    _ = G.card * ν.w g := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ν.nonneg g)

theorem large_atom {C : ℕ} (hn : 2 ≤ Fintype.card V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hs : Separated ν) (P : Fin m → V) (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, (Fintype.card V:ℝ)^(-(C:ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨g,hg⟩ := count_labels (by omega) hs P d he
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith only [hn']
  refine ⟨g,le_of_mul_le_mul_left (le_trans ?_ hg) (pow_pos hp m)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hp]
  calc
    _ ≤ (Fintype.card V:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn']) (by linarith only [hm])
    _ ≤ _ := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn'

end Five

end

section

namespace Five
open Finset WordBall LowDegree Law
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {ν : Prob V} {m s C : ℕ}

def errors (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ((univ.filter (fun x => F x ≠ A (g ∘ P) (g x))).card:ℝ)

def Predictable (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (m s : ℕ) (P : Fin m → V) (U : Finset V) (F : V → Fin s → ℕ)
      (A : (Fin m → V) → V → Fin s → ℕ),
    (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V) ∧
    Set.InjOn F {x | x ∉ U} ∧
    (U.card:ℝ) + errors ν P F A ≤ (Fintype.card V:ℝ)/10

def LabelConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → Predictable ν C

end Five

namespace WordBall
open Five
universe u
end WordBall

end

section

namespace Five
open Finset Law
open scoped Classical
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] {s m C : ℕ}

def trials (w : J → ℝ) (a : Fin s → J) := ∏ i, w (a i)

omit [Fintype J] in
lemma trials_nn (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : Fin s → J) : 0 ≤ trials w a :=
  prod_nonneg fun _ _ => hw _

lemma trials_total (w : J → ℝ) (ht : ∑ j, w j = 1) :
    ∑ a : Fin s → J, trials w a = 1 := by
  unfold trials
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => w)]
  simp only [ht,prod_const_one]

def separates (U : Finset V) (f : J → V → ℕ) (a : Fin s → J) : Prop :=
  Set.InjOn (fun x i => f (a i) x) {x | x ∉ U}

theorem logarithmic_trials {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hk : κ ≤ 1)
    (hs : 4*Real.log n ≤ κ*(s:ℝ)) : (n:ℝ)^2*(1-κ)^s ≤ 1/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have h : (1-κ)^s ≤ Real.exp (-(4*Real.log n)) := by
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hk)
      (by linarith only [Real.add_one_le_exp (-κ)] : 1-κ ≤ Real.exp (-κ)) s) ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hs]
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  rw [Real.exp_neg,show (4:ℝ)*Real.log n = (4:ℕ)*Real.log n by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (n:ℝ)^2 by nlinarith only [hn']) (sq_nonneg (n:ℝ))]

end
end Five

end

section

namespace Five
open Finset Law LowDegree
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {m s C : ℕ}

def countError (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ∑ x, ∑ i, |(F x i:ℝ) - A (g ∘ P) (g x) i|

def HasTests (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (t s m : ℕ) (U : Finset V) (w : Fin t → ℝ) (f : Fin t → V → ℕ)
      (P : (Fin s → Fin t) → Fin m → V)
      (A : (Fin s → Fin t) → (Fin m → V) → V → Fin s → ℕ) (κ : ℝ),
    20*U.card ≤ Fintype.card V ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V) ∧
    κ ≤ 1 ∧ 4*Real.log (Fintype.card V) ≤ κ*(s:ℝ) ∧
    (∀ x ∉ U, ∀ y ∉ U, x ≠ y → (∑ j, if f j x = f j y then w j else 0) ≤ 1-κ) ∧
    (∑ a, trials w a * countError ν (P a) (fun x i => f (a i) x) (A a)) ≤
      (Fintype.card V:ℝ)/50

def TestConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → HasTests ν C

end Five

namespace WordBall
open Five Sixteen
universe u
end WordBall

end

section

namespace DiameterSpecification

def graph : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).Connected ∧
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤
        Real.exp (C * Real.log n * Real.log (Real.log n))

def words : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Finset (Equiv.Perm (Fin n)),
      Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
    ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
      (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (Real.log n)) ∧
      w.prod = g

end DiameterSpecification

end

section

namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ}

def extend (q : Fin j → A) (a : A) : Fin (j+1) → A :=
  Fin.snoc (α := fun _ => A) q a

def Predictable (Y : A → E) (X : ∀ j : ℕ, (Fin j → A) → E) (m : ℕ) : Prop :=
  ∀ j, j < m → ∀ q : Fin j → A,
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ a, X (j+1) (extend q a) = X j q + O (Y a)

omit [Fintype A] in
theorem weight_extend (w : A → ℝ) (q : Fin j → A) (a : A) :
    trials w (extend q a) = trials w q * w a := by
  unfold trials extend
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem condition_last (w : A → ℝ) (f : (Fin (j+1) → A) → ℝ) :
    (∑ q, trials w q * f q) =
      ∑ q : Fin j → A, trials w q * ∑ a, w a * f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j+1) => A)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) * f (extend q a) = _
  rw [weight_extend,mul_assoc]

end Twenty

end

end BabaiDiameter
