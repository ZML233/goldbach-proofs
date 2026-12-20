import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.MomentBounds

/- Sieve estimates with a distinguished divisor in an extended range. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid


variable {u : UnitLen} {j m n : ℕ} {D : Support} {P : ℕ → Bank}
    {N K κ ε v C d : ℝ} {H : ℕ → MeasureFn}

theorem improved {η : ℝ} (hη : level-4*η ≤ ceiling)
    (ha : 2-N+κ/2 ≤ 20001/100000) (hmin : 1/4 ≤ N-K-2*κ)
    (b : Bounds u j n D P N K κ η H)
    (p : Majorant ε C v H) (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ)
    (hk' : κ ≤ N - 7/4) (hj : 0 < j) (hm : Even m)
    (hu : u.val*d = level) (h : Regular j m D)
    (hp : v < income d j m n D P) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let R := expansion u j m n D P
  have hR : v < gain R := (expansion_vol u hj m n D P hu).symm ▸ hp
  obtain ⟨I,hI,hI'⟩ := exists_between hR
  apply Rosser.density p hI hn hn' hk hk' ha hmin (weight_pos R)
  intro z
  filter_upwards [(eval_average z R).eventually (lt_mem_nhds hI')] with X hX
  have ht := (controls_expansion u X n h hm P (b.long X)).test hn'.le (b.visible X) (b.giant X)
  refine ⟨eval (score X) R,⟨ht.full,?_⟩,?_,le_of_lt hX⟩
  · intro T hL hU
    refine (ht.shortfall T hL hU).trans (mul_le_mul_of_nonneg_right ?_ (p.nn X T))
    rw [Sift.price,ask]
    apply max_le
    · unfold ceiling level at *
      linarith only [hU,hn']
    linarith only [hη]
  intro T ht
  apply eval_bound
  intro q hq
  have he := Profile.size_le (X := X) (singleton_subset_iff.mpr hq)
  rw [single_size] at he
  exact he.trans ((short_mem.mp ht).2.trans (by norm_num [level]))

def adjustFee (d R : ℕ) (w : ℝ) := (level-(↑(d*R):ℝ)*w)/4 + w/radix

lemma adjustFee_le {d R : ℕ} {w : ℝ} (hw : 0 < w) (h : (↑(d*R):ℝ)*w ≤ ceiling) :
    level-4*adjustFee d R w ≤ ceiling := by
  unfold adjustFee
  linarith [div_pos hw radix_real]

variable {d n j R i l lo hi : ℕ} {M : ℕ → Plane} {L : List ℕ} {w a b : ℝ}
lemma adjustFee_bound (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hs : finish R L i l < d*R) :
    (arch n j R L M i l:ℝ) ≤ (scaleArch n j R:ℝ) *
      (fee R w (adjustFee d R w) L i l * ((stamp d n j R L M i l:ℝ)/w)) := by
  have hp := (purse_info hs).1
  have hz := Nat.mul_pos (scaleArch_pos n hj hr) hp
  have ht : 2*radix * (arch n j R L M i l).toNat ≤
      stamp d n j R L M i l * (scaleArch n j R * purse d R L i l) :=
    le_of_lt ((Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _))
  have h := (Nat.cast_le (α := ℝ)).mpr ht
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  rw [show ((arch n j R L M i l).toNat:ℝ) = (arch n j R L M i l:ℝ) by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (arch_nn ..)],(purse_info hs).2] at h
  have hc := radix_real
  rw [fee,adjustFee]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hw.le]

theorem adjustFee_covers (n : ℕ) (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
     (ha : (lo:ℝ)*w ≤ a) (hb : b < (hi:ℝ)*w)
    (hs : hi+2 ≤ d*R) (D Ls : Support) (P : ℕ → Bank) :
    Covers n j R hi a b w (adjustFee d R w) D Ls P (tariff d n j R lo hi w D P) := by
  intro L _ i _ l _ hf ht
  have h₁ : lo ≤ finish R L i l := by
    exact_mod_cast (mul_le_mul_iff_left₀ hw).mp (ha.trans hf)
  have h₂ : start R L i l < hi := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hw).mp (ht.trans_lt hb)
  apply arch_admits hj hr
  rw [tariff,sticker,ite_eq_left (show inBill lo hi R L i l from ⟨h₁,h₂⟩)]
  exact adjustFee_bound hj hr hw (by unfold finish; omega)


variable {d j m n J Q R lo hi a b e r s : ℕ} {w K : ℝ} {P : ℕ → Bank}
    {u : UnitLen} {f : ℕ → ℕ} {D Ls : Support}

theorem extra_fund {d1 : ℕ} (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hu : u.val*d = level) (hw' : u.val = R*w)
    (he : e < d) (hs : hi+2 ≤ d*R) (ft : tapeOK (j*R) hi f)
    (hf : (outlay d1 n j R lo hi f D P (cells (d+1) b e j):ℤ) <
      proceeds d j m n D P * (pot:ℤ)^2) :
    ∃ C v, Majorant (w/radix) C v (charge u j R hi w (cells (d+1) b e j)
      (tariff d1 n j R lo hi w D P)) ∧ v < income d j m n D P := by
  let Ls := cells (d+1) b e j
  have hw₁ : (↑(d*R):ℝ)*w = level := by rw [Nat.cast_mul,mul_assoc,←hw',mul_comm,hu]
  have hp : (hi:ℝ)*w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show hi ≤ d*R by omega) :
      (hi:ℝ) ≤ ↑(d*R)) hw.le).trans (by rw [hw₁]; norm_num [level])
  have hw₂ : w ≤ 1 :=
    (le_mul_of_one_le_left hw.le (by exact_mod_cast (show 1 ≤ d*R by omega) :
      (1:ℝ) ≤ ↑(d*R))).trans (by rw [hw₁]; norm_num [level])
  have hu₁ : PriceBound u j R hi w (w/radix) Ls (tariff d1 n j R lo hi w D P)
      (highMass R) (sand w f) := by
    refine ⟨div_pos hw radix_real,?_,hw,hr,hw',hp,tariff_nn _ _ _ _ _ _ _ hw _ _ _,
      ?_,tapeOK.sound ft hw⟩
    · exact (div_le_self hw.le (by norm_num [radix] : (1:ℝ) ≤ radix)).trans hw₂
    intro L hL
    obtain ⟨_,_,hz,hk⟩ := mem_cells.mp hL
    exact highMass_bound hr hj hw hu fun k hk' => ⟨(hk k hk').1,
      ((List.single_le_sum (fun i _ => Nat.zero_le i) k hk').trans hz).trans_lt he⟩
  obtain ⟨C,hC⟩ := hu₁.majorant
  refine ⟨C,_,hC,lt_of_le_of_lt (dues_le hr hw f D P Ls)
    (lt_of_lt_of_le ?_ (proceeds_le d hj m n D P))⟩
  apply (div_lt_iff₀ (pow_pos pot_real 2)).mpr
  exact_mod_cast hf


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid

variable {d1 d j m n J Q R lo hi a b e r s : ℕ} {w K : ℝ} {P : ℕ → Bank}
    {u : UnitLen} {f : ℕ → ℕ} {D Ls : Support}
theorem strong_justify (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hu : u.val*d = level) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ)) - level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hbound : 179999/100000 < u.val*(Q/(J:ℝ)))
    (hmin : 1/4 ≤ (lo:ℝ)*w)
    (_hbonus : (↑(d1*R):ℝ)*w ≤ ceiling) (hd₁ : d ≤ d1)
    (hhi' : hi+2 ≤ d*R) (hg : guards d j n D P)
    (hv : dash n j J s Q D P (cells (d+1) r a j)) :
    ∃ N κ : ℝ, 7/4 < N ∧ N < 9/5 ∧ 0 < κ ∧ κ ≤ N - 7/4 ∧
      2-N+κ/2 ≤ 20001/100000 ∧ 1/4 ≤ N-K-2*κ ∧
      Bounds u j n D P N K κ (adjustFee d1 R w)
        (charge u j R hi w (cells (d+1) b e j) (tariff d1 n j R lo hi w D P)) := by
  obtain ⟨η,hη,hfull⟩ := near D P n hu hj (by positivity : (0:ℝ) ≤ Q/(J:ℝ)) ha ha'
    (dash_sound hj hJ hs hv)
  let t := u.val * (Q/(J:ℝ))
  let η' := min η (t-179999/100000)
  have hη' : 0 < η' := lt_min hη (sub_pos.mpr hbound)
  let κ := min η' (min (t-7/4) (t-K-lo*w)) / 3
  have hκ : 0 < κ := div_pos (lt_min hη' (lt_min (sub_pos.mpr hn) (sub_pos.mpr hlo))) (by norm_num)
  have hh : 3*κ ≤ η' ∧ 3*κ ≤ t-7/4 ∧ 3*κ ≤ t-K-lo*w := by
    unfold κ
    rw [show ∀ x : ℝ, 3*(x/3)=x by intro; ring]
    exact ⟨min_le_left _ _,le_trans (min_le_right ..) (min_le_left ..),
      le_trans (min_le_right ..) (min_le_right ..)⟩
  have hkv := hh.1.trans (min_le_left η (t-179999/100000))
  have hkh := hh.1.trans (min_le_right η (t-179999/100000))
  change t ≤ 9/5 at hn'
  have ht : t-κ-level < (hi:ℝ)*w := by change t-level ≤ _ at hhi; linarith only [hhi,hκ]
  refine ⟨t-κ,κ,by linarith only [hh.2.1,hκ],by linarith only [hn',hκ],hκ,
    by linarith only [hh.2.1,hκ],by linarith only [hkh,hκ],
    by linarith only [hh.2.2,hmin],fun X A _ ha => guards_long hu hg X A ha,?_,?_⟩
  · intro X U h₁ h₂
    exact hfull X U (by change t-η ≤ _; linarith only [hkv,hκ,h₁])
      (by change _ ≤ t; linarith only [h₂,hκ])
  intro X T h₁ h₂
  have hc := adjustFee_covers (lo := lo) n hj hr hw le_rfl ht
    (hhi'.trans (Nat.mul_le_mul_right R hd₁)) D (cells (d+1) b e j) P
  exact hc.bound (tariff_nn _ _ _ _ _ _ _ hw _ _ _) hu hb hw hw'
    (by change t-level ≤ _ at he; linarith only [he,hκ])
    (by unfold level; linarith only [hn',hκ]) ht
    (by linarith only [hh.2.2,h₁]) h₂

theorem strong_certify {i p Dlen : ℕ} (hu : u.val*d = level)
    (hj : 0 < j) (hr : 0 < R) (hw : 0 < w) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ))-level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hbound : 179999/100000 < u.val*(Q/(J:ℝ)))
    (hmin : 1/4 ≤ (lo:ℝ)*w)
    (hbonus : (↑(d1*R):ℝ)*w ≤ ceiling) (hd₁ : d ≤ d1)
    (hhi' : hi+2 ≤ d*R) (hed : e < d) (hK : 1 < K)
    (hp : 0 < p) (hi' : (i:ℝ) < K*p) (hm : Even m)
    (hs' : reduction j m Dlen ≤ 1/2)
    (hg : guards d j n (support d j Dlen) P)
    (hv : dash n j J s Q (support d j Dlen) P (cells (d+1) r a j))
    (ft : tapeOK (j*R) hi f)
    (hf : (outlay d1 n j R lo hi f (support d j Dlen) P (cells (d+1) b e j):ℤ) <
      proceeds d j m n (support d j Dlen) P * (pot:ℤ)^2) : Shared.Common i p := by
  obtain ⟨N,κ,hN,hN',hk,hk',hup,hlo',hb'⟩ := strong_justify hj hr hw hu hw' hJ hs ha ha' hb hn hn'
    he hlo hhi hbound hmin hbonus hd₁ hhi' hg hv
  obtain ⟨C,v,hc,hv'⟩ := extra_fund hj hr hw hu hw' hed hhi' ft hf
  obtain ⟨A,hA,δ,hδ,ha⟩ := improved (adjustFee_le hw hbonus) hup hlo' hb' hc hN hN' hk hk' hj hm hu (support_regular hs') hv'
  exact Shared.common_of_density A hA hK hp hi' hδ ha


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

variable {Z B N K κ : ℝ} {z X y q m n : ℕ} {f H E : MeasureFn}

def prepaid (Z : ℝ) (f : MeasureFn) (T : Parts) := f T + (if T = ∅ then Z else 0)

lemma prepaid_sum (Z : ℝ) (f : MeasureFn) (w : ℕ → ℝ) (X : ℕ) (U : Parts) :
    ∑ T ∈ short X level U, mon w T * prepaid Z f T =
      (∑ T ∈ short X level U, mon w T * f T) + Z := by
  have h : ∅ ∈ short X level U := short_mem.mpr ⟨empty_subset _,by norm_num [size,level]⟩
  simp only [prepaid,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',h,ite_true]
  simp [mon]

lemma prepaid_model (Z : ℝ) (f : MeasureFn) (z X : ℕ) :
    model z X (prepaid Z f) = model z X f + Z := prepaid_sum _ _ _ _ _

lemma prepaid_eval (Z : ℝ) (f : MeasureFn) (X : ℕ) (U : Parts) :
    evaluate X (prepaid Z f) U = evaluate X f U + Z := prepaid_sum _ _ _ _ _

lemma prepaid_bound (hz : 0 ≤ Z) (hf : ∀ T ∈ short X level (pool z X), |f T| ≤ B) :
    ∀ T ∈ short X level (pool z X), |prepaid Z f T| ≤ B + Z := by
  intro T ht
  apply (abs_add_le _ _).trans
  exact add_le_add (hf T ht) (by split <;> simp [hz,abs_of_nonneg])

def remainder (z X n q : ℕ) := actual z X ((n^2+1)/q)

lemma remainder_eq (z X : ℕ) (hq : 0 < q) (he : n^2+1 = q*m) :
    remainder z X n q = actual z X m := by
  rw [remainder,he,Nat.mul_div_cancel_left _ hq]

def reserve (z X : ℕ) (Z : ℝ) (E : MeasureFn) (n q : ℕ) :=
  divides q n * max 0 (Z - E (remainder z X n q))

lemma reserve_nn (z X : ℕ) (Z : ℝ) (E : MeasureFn) (n q : ℕ) :
    0 ≤ reserve z X Z E n q := by
  unfold reserve divides
  split <;> positivity

structure Tender (X : ℕ) (N K κ : ℝ) (f H E : MeasureFn) : Prop where
  full : ∀ U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
    evaluate X f U + E U ≤ 0
  giant : ∀ U, size X U ≤ N → ∀ p ∈ U, level < score X p → E U = 0
  shortfall : ∀ T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
    evaluate X f T ≤ ask (size X T) * H T
  nn : ∀ U, 0 ≤ E U

lemma Tender.proposal (h : Tender X N K κ f H E) : Proposal X N K κ f H :=
  ⟨fun U hl hu hv => (le_add_of_nonneg_right (h.nn U)).trans (h.full U hl hu hv),h.shortfall⟩

lemma Tender.paid (h : Tender X N K κ f H E) (G : Mesh) (hG : G.Fine) (hx : 1 < X)
    (hn : N ≤ 9/5) (hk : 0 < κ) (hmin : 1/4 ≤ N-K-2*κ) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |f T| ≤ B) (hh : ∀ T, 0 ≤ H T)
    (U : Parts) (hs : U ⊆ pool z X) (hq : q ∉ U) (hl : N-κ ≤ size X U) (hu : size X U ≤ N)
    (hsm : ∀ p ∈ U, score X p ≤ K) :
    evaluate X (retain X κ B G.tau f) U + E U ≤ G.umbrella X q (stock z X G.tau) H U := by
  by_cases hall : ∀ p ∈ U, score X p ≤ level
  · have ht := G.umbrella_nn hG hh X q (stock z X G.tau) U
    rw [retain_eval X κ B (hG.trans (by norm_num [level]))]
    exact (add_le_add_left (sub_le_self _ (mul_nonneg (penalty_nn hk hb) (dust_nn _ _ _))) _).trans
      ((h.full U hl hu hall).trans ht)
  push Not at hall
  obtain ⟨p,hp,hp'⟩ := hall
  rw [h.giant U hu p hp hp',add_zero]
  exact h.proposal.paid G hG hx hn hk hmin hb hg hh U hs hq hl hu hsm

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh
variable (G : Mesh) {y X : ℕ} {C v δ B N κ K Z : ℝ} {A : Strip} {H : ℕ → MeasureFn}
lemma funded {E : MeasureFn} (h : G.Fine) (hx : 5 ≤ X) (hA : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ,
    n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual (sfMod y) X m) ∧ size X (actual (sfMod y) X m) ≤ N)
    (hh : ∀ T, 0 ≤ H X T) (hb : 0 < B)
    (ht : (∑ T ∈ (pool (sfMod y) X).powerset, mon (wt X) T) ≤ Real.exp 4)
    (hv : ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ stock (sfMod y) X G.tau)
    (hearn : rowSum y X (fun n => ∑ q ∈ A.set X, reserve (sfMod y) X Z E n q) ≤
      C*A.mass X*total X)
    (hs : rowSum y X (fun n => ∑ q ∈ A.set X, G.tax (sfMod y) X (H X) n q) ≤
      (v+δ)*A.mass X*total X)
    {f : MeasureFn} (hg : ∀ T ∈ short X level (pool (sfMod y) X), |f T| ≤ B)
    (hm : v+2*δ+C ≤ model (sfMod y) X f)
    (hn : ∀ U ⊆ pool (sfMod y) X, N-κ ≤ size X U → size X U ≤ N →
      (∀ p ∈ U, score X p ≤ K) → ∀ q, q ∉ U →
      evaluate X f U ≤ G.umbrella X q (stock (sfMod y) X G.tau) (H X) U + (Z - E U)) :
    Nonempty (Grant A K (δ/Profile.bound B) y X) := by
  let z := sfMod y
  have hp : 0 < Profile.bound B := mul_pos (Real.exp_pos 4) hb
  have hx1 : 1 < X := by omega
  refine ⟨⟨Profile.support z X,coefficient X (normalize B f),?_,normalized_norm hb ht hg,
    (fun n q => (G.tax z X (H X) n q + reserve z X Z E n q)/Profile.bound B),?_,?_,?_,?_⟩⟩
  · intro m hm'
    obtain ⟨h0,hu,hc⟩ := support_ok (le_refl (sfMod y)) hx1 hm'
    exact ⟨h0,hu,hc,coefficient_le (normalized hb hg) hm'⟩
  · exact fun n q => div_nonneg (add_nonneg (G.tax_nn h hh _ _ _ _) (reserve_nn ..)) hp.le
  · have ha : 0 ≤ A.mass X := sum_nonneg fun p _ => dens_nn _
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm ha)
      (total_pos (by omega : 0 < X)).le
    have he' : rowSum y X (fun n => ∑ q ∈ A.set X, (G.tax z X (H X) n q + reserve z X Z E n q)/Profile.bound B) =
        rowSum y X (fun n => ∑ q ∈ A.set X, (G.tax z X (H X) n q + reserve z X Z E n q))/Profile.bound B := by
      simp only [rowSum,←sum_div,←mul_div_assoc]
    rw [normalized_mean,he',div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,←sub_div,div_le_div_iff_of_pos_right hp]
    unfold z
    simp only [rowSum,sum_add_distrib,mul_add] at hearn hs ⊢
    linarith only [he,hs,hearn]
  · intro n hn' q hq hd
    obtain ⟨m,he⟩ := hd
    have hq0 := (A.bounds hx1 hq).1.pos
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
    have hd' : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
    have hu := value_bound hx (mem_Ioc.mp hn').2
    have hl := (Nat.le_of_dvd (by positivity) hd').trans (hu.1.trans hu.2)
    rw [normalized_sum hq0 hm0 he,div_le_one hp]
    exact score_bound hb.le (actual_le z hx1 hm0 hl) (fun T hT =>
      hg T (short_mem.mpr ⟨(short_mem.mp hT).1.trans (actual_sub z X m),(short_mem.mp hT).2⟩))
  intro n hn' q hq hd hsq hm'
  obtain ⟨m,he⟩ := hd
  have hqp := (A.bounds hx1 hq).1
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
  have hqm : q ∉ actual z X m := by
    intro hh'
    have hd' := (Nat.mem_primeFactors.mp (mem_inter.mp hh').1).2.1
    have hdiv : q*q ∣ n^2+1 := by rw [he]; exact mul_dvd_mul_left _ hd'
    exact hqp.not_isUnit (hsq q hdiv)
  rw [normalized_sum hqp.pos hm0 he,G.tax_eq h _ hv hqp he,div_le_div_iff_of_pos_right hp]
  obtain ⟨hl,hu⟩ := hA n hn' q hq m he hsq
  rw [reserve,divides,ite_eq_left (show q ∣ n^2+1 from ⟨m,he⟩),one_mul,remainder_eq z X hqp.pos he]
  exact le_trans (hn _ (actual_sub _ _ _) hl hu (actual_small hx1 he hm') q hqm) (add_le_add le_rfl (le_max_right _ _))

end Mesh

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {κ B N K ε C v I : ℝ} {H : ℕ → MeasureFn}

def Earns (Z γ : ℝ) (E : ℕ → ℕ → MeasureFn) :=
  ∀ A : Strip, A.b ≤ 20001/100000 → ∀ y : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    rowSum y X (fun n => ∑ q ∈ A.set X, reserve (sfMod y) X Z (E (sfMod y) X) n q) ≤
      (Z-γ+δ)*A.mass X*total X

theorem promoted {Z γ : ℝ} {E : ℕ → ℕ → MeasureFn} (hZ : 0 ≤ Z) (hE : Earns Z γ E) (p : Majorant ε C v H) (hp : v < I+γ)
    (_hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (_hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ 20001/100000) (hmin : 1/4 ≤ N-K-2*κ) (hb : 0 < B)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Tender X N K κ f (H X) (E z X) ∧
      (∀ T ∈ short X level (pool z X), |f T| ≤ B) ∧ I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let δ := (I+γ-v)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty Profile.bound; positivity
  have he := p.precision
  let t := min (min (1/1000000:ℝ) ε) (min ((ε/2)^6/18) (δ/(2*L)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨G,hf,hg,_⟩ := Mesh.choose_mesh ht
  unfold t at hg
  simp only [le_min_iff] at hg
  obtain ⟨⟨hG,hG'⟩,hprec,hbudget⟩ := hg
  have hs : 18*G.tau ≤ (ε/2)^6 := by linarith only [hprec]
  have hloss : L * (2*G.tau) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp hbudget]
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have ha' : A.b ≤ 20001/100000 := ha
  have hp' : 0 < Profile.bound (B+L+Z) := mul_pos (Real.exp_pos _) (by positivity)
  have hd' := div_pos hd hp'
  refine ⟨A,ha'.trans_lt (by norm_num),_,div_pos (mul_pos hd' A.limit_pos) (by norm_num),
    positive A hd' ?_⟩
  intro y
  let z := sfMod y
  have ht' := G.tax_bound hG hf (le_refl (sfMod y)) ha' (le_max_left 1 C) hd p.nn
    (fun X T => (p.cap X T).trans (le_max_right 1 C)) (p.budget z G.tau G.tpos hG' hs)
  filter_upwards [eventually_ge_atTop (5:ℕ), h z,actual_size A z (by positivity : 0 < κ/4),
    pool_total z,ht',hE A ha' y _ hd,G.bundled z A hG,atom_mean z G.tpos (hG.trans (by norm_num [level]))]
    with X hx hg ha'' ht hu hr hv ha₀
  obtain ⟨g,hprop,hb',hi⟩ := hg
  have ha₁ : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ, n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ N := by
    intro n hn'' q hq m he hsq
    obtain ⟨h1,h2⟩ := ha'' n hn'' q hq m he hsq
    dsimp only [A] at h1 h2
    constructor <;> linarith
  refine G.funded hG hx ha₁ (p.nn X) (add_pos_of_pos_of_nonneg (add_pos hb hL) hZ) ht hv.2 hr hu
    (prepaid_bound hZ (retain_bd hk hb hb' G.tau)) ?_ ?_
  · rw [prepaid_model,retain_model]
    have hle := (mul_le_mul_of_nonneg_left ha₀ hL.le).trans hloss
    unfold L δ at *
    linarith only [hle,hi]
  intro U hs' hl hu' hall q hq
  rw [prepaid_eval]
  have hh := hprop.paid G hG (by omega) hn'.le hk hmin hb hb' (p.nn X) U hs' hq hl hu' hall
  linarith only [hh]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh
variable (G : Mesh) {X z p q : ℕ} {T U : Parts} {H : MeasureFn}

lemma rim_short (h : G.Fine) {s : ℝ} (hl : 1/4 ≤ s) (hs : s ≤ level) :
    G.rim (G.index s) ≤ 4/5 := by
  apply (mul_le_mul_iff_left₀ G.mpos).mp
  apply le_trans (G.rim_upper (G.index_ge h s))
  linarith only [G.index_cap h hl hs,G.mpos]

lemma short_owns (h : G.Fine) (hx : 1 < X) (hu : U ⊆ pool z X)
    (hp : 4/5 < score X p) (ht : T = U.erase p ∩ stock z X G.tau)
    (ha : T ∈ area X ((stock z X G.tau).erase q)) : 1 ≤ G.shield X q T U := by
  have hb := area_mem.mp ha
  let k := G.index (size X T)
  have hc : G.rim k ≤ 4/5 := G.rim_short h hb.2.1 hb.2.2
  have he : hist (remove (G.bins X) (insert q T)) k U = 0 := by
    rw [hist_eq (bounded_zero _)]
    intro i hi
    rw [Pi.zero_apply,card_eq_zero,←disjoint_iff_inter_eq_empty,disjoint_left]
    intro r hr he
    obtain ⟨hr',hne⟩ := mem_sdiff.mp he
    obtain ⟨_,hl,hs⟩ := (G.heap_mem hx).mp (sub_heap hi hr')
    have hne' : r ≠ p := by
      rintro rfl
      exact hp.not_ge (hs.trans hc)
    apply hne
    apply mem_insert_of_mem
    rw [ht]
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨hne',hr⟩,stock_mem.mpr ⟨hu hr,hl⟩⟩
  have hh : T ⊆ U := by rw [ht]; exact inter_subset_left.trans (erase_subset _ _)
  unfold shield
  dsimp only
  rw [hit,ite_eq_left hh,one_mul,he]
  exact avg_owns (range_mono (G.index_ge h _))

lemma owns_above (h : G.Fine) (hx : 1 < X) (hu : U ⊆ pool z X)
    (hh : ∀ T, 0 ≤ H T) (hp : 4/5 < score X p) (hq : q ∉ U)
    (ht : T = U.erase p ∩ stock z X G.tau)
    (hl : 1/4 ≤ size X T) (hs : size X T ≤ level) :
    ask (size X T) * H T ≤ G.umbrella X q (stock z X G.tau) H U := by
  have ha : T ∈ area X ((stock z X G.tau).erase q) := by
    rw [area_mem]
    refine ⟨?_,hl,hs⟩
    rw [ht]
    intro r hr
    obtain ⟨hu,hv⟩ := mem_inter.mp hr
    exact mem_erase.mpr ⟨fun e => hq (e ▸ (mem_erase.mp hu).2),hv⟩
  refine le_trans (le_mul_of_one_le_right (mul_nonneg (ask_nn hs) (hh _))
    (G.short_owns h hx hu hp ht ha)) ?_
  apply single_le_sum _ ha
  intro A hA
  exact mul_nonneg (mul_nonneg (ask_nn (area_mem.mp hA).2.2) (hh _))
    (G.shield_nn h _ _ _ _)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def Available (X z : ℕ) (τ : ℝ) (H : MeasureFn) (U : Parts) (c : ℝ) :=
  c ≤ 0 ∨ ∃ p ∈ U, 4/5 < score X p ∧
    let T := U.erase p ∩ stock z X τ
    1/4 ≤ size X T ∧ size X T ≤ level ∧ c ≤ ask (size X T) * H T

structure Limited (X z : ℕ) (τ N K κ B : ℝ) (f H E : MeasureFn) : Prop where
  small : ∀ T ∈ short X level (pool z X), |f T| ≤ B
  cap : ∀ U ⊆ pool z X, N-κ ≤ size X U → size X U ≤ N →
    (∀ p ∈ U, score X p ≤ K) → evaluate X f U + E U ≤ Profile.bound B
  rare : ∀ U ⊆ pool z X, N-κ ≤ size X U → size X U ≤ N →
    (∀ p ∈ U, score X p ≤ K) → dust X τ U ≤ κ →
    Available X z τ H U (evaluate X f U + E U)

variable {X z q : ℕ} {κ B N K : ℝ} {H E f : MeasureFn}

lemma Limited.paid (G : Mesh) (hG : G.Fine) (hx : 1 < X)
    (h : Limited X z G.tau N K κ B f H E)
    (hk : 0 < κ) (hb : 0 < B) (hh : ∀ T, 0 ≤ H T)
    (U : Parts) (hs : U ⊆ pool z X) (hq : q ∉ U) (hl : N-κ ≤ size X U) (hu : size X U ≤ N)
    (hsm : ∀ p ∈ U, score X p ≤ K) :
    evaluate X (retain X κ B G.tau f) U + E U ≤ G.umbrella X q (stock z X G.tau) H U := by
  have hw := G.umbrella_nn hG hh X q (stock z X G.tau) U
  have hb' : 0 < Profile.bound B := mul_pos (Real.exp_pos _) hb
  have h0 : 0 ≤ penalty κ B * dust X G.tau U := mul_nonneg (penalty_nn hk hb) (dust_nn _ _ _)
  rw [retain_eval X κ B (hG.trans (by norm_num [level])),sub_add_eq_add_sub]
  rcases le_total (dust X G.tau U) κ with hd|hd
  · apply le_trans (sub_le_self _ h0)
    rcases h.rare U hs hl hu hsm hd with h₁|⟨p,hp,hp',h₁,h₂,h₃⟩
    · exact h₁.trans hw
    exact h₃.trans (G.owns_above hG hx hs hh hp' hq rfl h₁ h₂)
  have ht : Profile.bound B ≤ penalty κ B * dust X G.tau U :=
    (div_le_iff₀ hk).mp (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * Profile.bound B)) |>.trans
      (mul_le_mul_of_nonneg_left hd (penalty_nn hk hb))
  exact (sub_nonpos.mpr ((h.cap U hs hl hu hsm).trans ht)).trans hw
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {κ B N K ε C v I : ℝ} {H : ℕ → MeasureFn}

def Receives (A : Strip) (Z γ : ℝ) (E : ℕ → ℕ → MeasureFn) :=
  ∀ y : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    rowSum y X (fun n => ∑ q ∈ A.set X, reserve (sfMod y) X Z (E (sfMod y) X) n q) ≤
      (Z-γ+δ)*A.mass X*total X

theorem trade {γ b t₀ : ℝ} (ht₀ : 0 < t₀) (p : Majorant ε C v H) (hp : v < I+γ)
    (_hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (_hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hsell : ∀ A : Strip, A.b ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (Z : ℝ) (E : ℕ → ℕ → MeasureFn), 0 ≤ Z ∧ Receives A Z γ E ∧
        ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Limited X z τ N K κ B f (H X) (E z X) ∧
          I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let δ := (I+γ-v)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty Profile.bound; positivity
  have he := p.precision
  let t := min (min (1/1000000:ℝ) ε) (min ((ε/2)^6/18) (δ/(2*L)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨G,hf,hg,_⟩ := Mesh.choose_mesh (lt_min ht₀ ht)
  obtain ⟨hgt,hg⟩ := le_min_iff.mp hg
  unfold t at hg
  simp only [le_min_iff] at hg
  obtain ⟨⟨hG,hG'⟩,hprec,hbudget⟩ := hg
  have hs : 18*G.tau ≤ (ε/2)^6 := by linarith only [hprec]
  have hloss : L * (2*G.tau) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp hbudget]
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have ha' : A.b ≤ 20001/100000 := ha.trans hb₀
  obtain ⟨Z,E,hZ,hE,h⟩ := hsell A ha G.tau G.tpos hgt
  have hp' : 0 < Profile.bound (B+L+Z) := mul_pos (Real.exp_pos _) (by positivity)
  have hd' := div_pos hd hp'
  refine ⟨A,ha'.trans_lt (by norm_num),_,div_pos (mul_pos hd' A.limit_pos) (by norm_num),
    positive A hd' ?_⟩
  intro y
  let z := sfMod y
  have ht' := G.tax_bound hG hf (le_refl (sfMod y)) ha' (le_max_left 1 C) hd p.nn
    (fun X T => (p.cap X T).trans (le_max_right 1 C)) (p.budget z G.tau G.tpos hG' hs)
  filter_upwards [eventually_ge_atTop (5:ℕ), h z,actual_size A z (by positivity : 0 < κ/4),
    pool_total z,ht',hE y _ hd,G.bundled z A hG,atom_mean z G.tpos (hG.trans (by norm_num [level]))]
    with X hx hg ha'' ht hu hr hv ha₀
  obtain ⟨g,hprop,hi⟩ := hg
  have ha₁ : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ, n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ N := by
    intro n hn'' q hq m he hsq
    obtain ⟨h1,h2⟩ := ha'' n hn'' q hq m he hsq
    dsimp only [A] at h1 h2
    constructor <;> linarith
  refine G.funded hG hx ha₁ (p.nn X) (add_pos_of_pos_of_nonneg (add_pos hb hL) hZ) ht hv.2 hr hu
    (prepaid_bound hZ (retain_bd hk hb hprop.small G.tau)) ?_ ?_
  · rw [prepaid_model,retain_model]
    have hle := (mul_le_mul_of_nonneg_left ha₀ hL.le).trans hloss
    unfold L δ at *
    linarith only [hle,hi]
  intro U hs' hl hu' hall q hq
  rw [prepaid_eval]
  have hh := hprop.paid G hG (by omega) hk hb (p.nn X) U hs' hq hl hu' hall
  linarith only [hh]


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
structure Band (a b : ℝ) : Prop where
  left : a ≤ 1 - loss
  right : b ≤ 1/2
  limit : a + 4*b ≤ 2 - 2*loss

variable {a b : ℝ}
lemma exponents (h : Band a b) {X M N : ℝ} (hx : 1 < X) (hn : 1 ≤ N) (hmn : N ≤ M)
    (hm : M ≤ X ^ a) (hq : N ≤ X ^ b) :
    Real.log (M * N) / Real.log (2 * X) - 1 + loss ≤ Real.log N / Real.log (2 * X) ∧
    Real.log N / Real.log (2 * X) ≤
      (2 - Real.log (M * N) / Real.log (2 * X)) / 3 - 2 * loss / 3 := by
  have hp : 0 < N := by linarith
  have hp' : 0 < M := hp.trans_le hmn
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  have h2 : Real.log X ≤ Real.log (2*X) := Real.log_le_log hx0 (by linarith)
  have h2p : 0 < Real.log (2*X) := hl.trans_le h2
  have hM := Real.log_le_log hp' hm
  have hN := Real.log_le_log hp hq
  rw [Real.log_rpow hx0] at hM hN
  rw [Real.log_mul hp'.ne' hp.ne']
  have hma := mul_le_mul_of_nonneg_right h.left hl.le
  have hmb := mul_le_mul_of_nonneg_right h.limit hl.le
  unfold loss at *
  constructor <;> field_simp <;> linarith

theorem estimate (y : ℕ) (h₀ : Band a b) :
    ∀ᶠ X : ℕ in atTop, ∀ M N : ℝ, 1 ≤ N → N ≤ M → 2*(X:ℝ) ≤ M*N →
      M ≤ (X:ℝ) ^ a → N ≤ (X:ℝ) ^ b →
      ∀ (S T : Finset ℕ) (c d : ℕ → ℝ),
        (∀ m ∈ S, (m : ℝ) ∈ Set.Ioc M (2*M) ∧ m.Coprime (sfMod y) ∧
          |c m| ≤ (m.divisors.card : ℝ)^2) →
        (∀ q ∈ T, (q : ℝ) ∈ Set.Ioc N (2*N) ∧ q.Coprime (sfMod y) ∧ Squarefree q ∧ |d q| ≤ 1) →
        |bilinear y X S T c d| ≤ (X:ℝ) ^ (1 - loss/32) := by
  have ht := sf_typeII_power y (ν := loss) (by norm_num [loss]) (by norm_num [loss])
  filter_upwards [eventually_gt_atTop (1 : ℕ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht]
    with X hx h
  intro M N hn hmn hp hm hq S T c d hS hT
  obtain ⟨ha,hb⟩ := exponents h₀ (by exact_mod_cast hx : 1 < (X : ℝ)) hn hmn hm hq
  have hres := h M N hn hmn hp ha hb S T (fun m h => (hS m h).1)
    (fun q h => ⟨(hT q h).2.2.1, (hT q h).1.1.le, (hT q h).1.2⟩)
    (fun m => (c m : ℂ)) (fun q => (d q : ℂ))
    (fun m h => by simpa only [Complex.norm_real, Real.norm_eq_abs, one_mul] using (hS m h).2.2)
    (fun q h => by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hT q h).2.2.2)
  have heq : (bilinear y X S T c d : ℂ) = ∑ m ∈ S, ∑ q ∈ T,
      (c m : ℂ) * d q * (abs_realRootWindowError (sfFam y) X ((sfFam y).mass * X) (m*q) : ℂ) := by
    simp only [bilinear, Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro m hm'
    apply sum_congr rfl
    intro q hq'
    rw [remTerm_eq (by omega) ((hS m hm').2.1.mul_left (hT q hq').2.1)]
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at hres
  exact hres

def supported (a b : ℝ) (y X : ℕ) (S T : Finset ℕ) (c d : ℕ → ℝ) : Prop :=
  (∀ m ∈ S, 1 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ a ∧ m.Coprime (sfMod y) ∧
     |c m| ≤ (m.divisors.card : ℝ)^2) ∧
  (∀ q ∈ T, 1 < q ∧ (q:ℝ) ≤ (X:ℝ) ^ b ∧ q.Coprime (sfMod y) ∧
     Squarefree q ∧ |d q| ≤ 1) ∧
  (∀ m ∈ S, ∀ q ∈ T, 8*(X:ℝ) ≤ (m:ℝ) * q)

lemma box_order {X m q M N : ℝ} (hx : 1 < X) (hn : N ≤ X ^ (1/2:ℝ)) (hnp : 1 ≤ N)
    (hm : m ≤ 2*M) (hM : 0 < M) (hq : q ≤ 2*N) (hq0 : 0 ≤ q) (hmq : 8*X ≤ m*q) :
    N ≤ M ∧ 2*X ≤ M*N := by
  have hp := mul_le_mul hm hq hq0 (by positivity)
  have hb : 2 * X ≤ M*N := by linarith only [hp, hmq]
  refine ⟨?_,hb⟩
  have hu : N*N ≤ X := by
    calc N*N ≤ X ^ (1/2:ℝ) * X ^ (1/2:ℝ) :=
            mul_self_le_mul_self (by linarith) hn
       _ = X ^ (1 : ℝ) := by rw [← Real.rpow_add (by linarith : 0 < X)]; norm_num
       _ ≤ X := by simp
  exact le_of_mul_le_mul_right (hu.trans (by linarith only [hx,hb])) (by linarith)

theorem large (y : ℕ) (w : Band a b) : ∀ᶠ X : ℕ in atTop, ∀ S T c d, supported a b y X S T c d →
    |bilinear y X S T c d| ≤ (4 * Real.log X)^2 * (X:ℝ) ^ (1 - loss/32) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), estimate y w] with X hx hbox
  intro S T c d h
  obtain ⟨hs,ht,hst⟩ := h
  have hx0 : 0 < X := by omega
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hx
  have ha := w.left
  unfold loss at ha
  rw [bi_split c d (fun m hm => le_X_of_pow hx0 (hs m hm).2.1 (by linarith only [ha]))
    (fun q hq => le_X_of_pow hx0 (ht q hq).2.1 (by linarith only [w.right]))]
  have hblock (i j : ℕ) : |bilinear y X (sect S i) (sect T j) c d| ≤ (X:ℝ) ^ (1 - loss/32) := by
    rcases (sect S i).eq_empty_or_nonempty with he | ⟨m,hm⟩
    · rw [he, bilinear, sum_empty, abs_zero]; positivity
    rcases (sect T j).eq_empty_or_nonempty with he | ⟨q,hq⟩
    · rw [he, bilinear]; simp only [sum_empty, sum_const_zero,abs_zero]; positivity
    obtain ⟨hmS,hm'⟩ := mem_filter.mp hm
    obtain ⟨hqT,hq'⟩ := mem_filter.mp hq
    have hmI := in_bin (hs m hmS).1 hm'
    have hqI := in_bin (ht q hqT).1 hq'
    have hn : 1 ≤ scale j := one_le_pow₀ (by norm_num)
    have hM := hmI.1.le.trans (hs m hmS).2.1
    have hN := hqI.1.le.trans (ht q hqT).2.1
    obtain ⟨h₁,h₂⟩ := box_order hx1 (hN.trans (Real.rpow_le_rpow_of_exponent_le hx1.le w.right)) hn hmI.2 (by unfold scale; positivity)
      hqI.2 (Nat.cast_nonneg _) (hst m hmS q hqT)
    apply hbox _ _ hn h₁ h₂ hM hN
    · intro m hm
      obtain ⟨hs',hi⟩ := mem_filter.mp hm
      exact ⟨in_bin (hs m hs').1 hi, (hs m hs').2.2⟩
    · intro q hq
      obtain ⟨ht',hj⟩ := mem_filter.mp hq
      exact ⟨in_bin (ht q ht').1 hj, (ht q ht').2.2⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu : (∑ i ∈ blocks X, |∑ j ∈ blocks X, bilinear y X (sect S i) (sect T j) c d|) ≤
      ∑ _i ∈ blocks X, ∑ _j ∈ blocks X, (X:ℝ) ^ (1 - loss/32) :=
    sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hblock i j)
  refine hu.trans ?_
  rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (blocks_le hx) 2) (by positivity)

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z y : ℕ} {a b C : ℝ} {P U : Parts}

lemma factSize (hz : sfMod y ≤ z) (hx : 1 < X) (h : U ⊆ pool z X)
    {a r : ℝ} (hl : 0 < r) (hm : r ≤ size X U) (hu : size X U ≤ a) (ha : a ≤ level) :
    1 < num U ∧ (X:ℝ)^r ≤ num U ∧ (num U:ℝ) ≤ (X:ℝ)^a ∧ (num U).Coprime (sfMod y) := by
  have hp := (allPrime_pool _ _).sub h
  have hs : num U ∈ Profile.support z X :=
    mem_image.mpr ⟨U,short_mem.mpr ⟨h,hu.trans ha⟩,rfl⟩
  have hv := num_pos hp
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hx₀ := zero_lt_one.trans hx'
  have he : (X:ℝ)^r ≤ num U := by
    rw [← Real.log_le_log_iff (by positivity) (by exact_mod_cast hv),Real.log_rpow hx₀]
    rw [← num_score X hp,score] at hm
    exact (le_div_iff₀ (Real.log_pos hx')).mp hm
  have hl' : (1:ℝ) < num U := (Real.one_lt_rpow hx' hl).trans_le he
  refine ⟨by exact_mod_cast hl',he,?_,(support_ok hz hx hs).2.2⟩
  rw [←num_score X hp,score_le hv hx] at hu
  exact (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))

structure Cross {α β : Type} (F : Batch α) (G : Batch β) (P : Parts) (X : ℕ) (C a b : ℝ) : Prop where
  left : F.Regular P C
  right : G.Regular P C
  far : ∀ A ∈ F.goods, 22/25 ≤ size X A ∧ size X A ≤ a
  near : ∀ B ∈ G.goods, 9/50 ≤ size X B ∧ size X B ≤ b
  separate : ∀ A ∈ F.goods, ∀ B ∈ G.goods, Disjoint A B

variable {α β : Type} {F : Batch α} {G : Batch β}

lemma Cross.rangeOK (h : Cross F G P X C a b) (hc : 0 < C) (hx : 1 < X)
    (hz : sfMod y ≤ z) (hP : P ⊆ pool z X) (ha : a ≤ level) (hb : b ≤ level)
    (hpow : 8 ≤ (X:ℝ)^(3/50:ℝ)) :
    supported a b y X F.nums G.nums (F.scaled C) (G.scaled C) ∧
    ∀ m ∈ F.nums, ∀ q ∈ G.nums, m.Coprime q := by
  have hp := (allPrime_pool _ _).sub hP
  have hs := fun A hA => factSize hz hx ((h.left.sub A hA).trans hP)
    (by norm_num : (0:ℝ)<22/25) (h.far A hA).1 (h.far A hA).2 ha
  have ht := fun B hB => factSize hz hx ((h.right.sub B hB).trans hP)
    (by norm_num : (0:ℝ)<9/50) (h.near B hB).1 (h.near B hB).2 hb
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro m hm
    have hw := F.coeff_bound hp h.left hc hm
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
    obtain ⟨h0,_,h1,h2⟩ := hs A hA
    have hcard : 0 < (num A).divisors.card :=
      card_pos.mpr ⟨_,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
    exact ⟨h0,h1,h2,hw.trans (one_le_pow₀ (by exact_mod_cast (show 1 ≤ (num A).divisors.card by omega)))⟩
  · intro q hq
    have hw := G.coeff_bound hp h.right hc hq
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
    obtain ⟨h0,_,h1,h2⟩ := ht B hB
    exact ⟨h0,h1,h2,(hp.sub (h.right.sub B hB)).sf,hw⟩
  · intro m hm q hq
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
    have hx0 : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    refine le_trans (mul_le_mul_of_nonneg_right hpow hx0.le) ?_
    refine le_trans ?_ (mul_le_mul (hs A hA).2.1 (ht B hB).2.1 (by positivity) (by positivity))
    rw [←Real.rpow_add hx0,show (22/25:ℝ)+9/50 = 3/50+1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  intro m hm q hq
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
  exact (hp.sub (h.left.sub A hA)).num_cop (hp.sub (h.right.sub B hB)) (h.separate A hA B hB)

lemma product_identity (hp : AllPrime P) (h : Cross F G P X C a b) (hc : 0 < C) (y : ℕ) :
    residue y X (fun w => F.cost w * G.cost w) =
      C^2 * ((∑ m ∈ F.nums, ∑ q ∈ G.nums,
        F.scaled C m * G.scaled C q * rowSum y X (divides (m*q))) -
        massNorm F.nums (F.scaled C) * massNorm G.nums (G.scaled C) * total X) := by
  have hcop : ∀ m ∈ F.nums, ∀ q ∈ G.nums, m.Coprime q := by
    intro m hm q hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    exact (hp.sub (h.left.sub A ha)).num_cop (hp.sub (h.right.sub B hb)) (h.separate A ha B hb)
  unfold residue
  simp_rw [F.cost_on hp h.left hc,G.cost_on hp h.right hc,
    F.cost_dens hp h.left hc,G.cost_dens hp h.right hc,
    mul_mul_mul_comm C _ C,←sq]
  rw [←row_product y X _ _ _ _ hcop]
  unfold rowSum
  simp only [mul_sub,mul_sum,mul_left_comm (C^2) (sfWeight _ _ _),mul_assoc]

lemma mean_eq {X y : ℕ} {S T : Finset ℕ} {c d : ℕ → ℝ}
    (ha : supported a b y X S T c d) (hc : ∀ m ∈ S, ∀ q ∈ T, m.Coprime q) :
    (∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q))) -
      (massNorm S c * massNorm T d) * total X =
        bilinear y X S T c d := by
  rw [massNorm, massNorm, sum_mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, bilinear]
  refine sum_congr rfl fun m hm => sum_congr rfl fun q hq => ?_
  unfold remTerm dens
  rw [rho_mul (Nat.lt_trans Nat.zero_lt_one (ha.1 m hm).1) (Nat.lt_trans Nat.zero_lt_one (ha.2.1 q hq).1) (hc m hm q hq),
      Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
  ring

theorem uniform {ε : ℝ} (hz : sfMod y ≤ z) (w : Band a b) (ha : a ≤ level)
    (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P ⊆ pool z X,
      ∀ (α β : Type) (F : Batch α) (G : Batch β), Cross F G P X C a b →
      |residue y X (fun w => F.cost w * G.cost w)| ≤ ε * total X := by
  have hb := w.right.trans (by norm_num [level] : (1:ℝ)/2 ≤ level)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/50)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ), hpow.eventually_ge_atTop 8,
    large y w,error_small (show 0 < ε/C^2 by positivity)] with X hx hp hL hs
  intro P hP α β F G h
  obtain ⟨hv,hcop⟩ := h.rangeOK hc hx hz hP ha hb hp
  rw [product_identity ((allPrime_pool _ _).sub hP) h hc,mean_eq hv hcop,
    abs_mul,abs_of_nonneg (sq_nonneg C)]
  refine (mul_le_mul_of_nonneg_left ((hL _ _ _ _ hv).trans hs) (sq_nonneg C)).trans ?_
  exact le_of_eq (by field_simp)

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {A B P : Parts}

def select (M A : Parts) := if A ⊆ M then (2:ℝ)^A.card else 0
def avoid (M A : Parts) := if Disjoint A M then (2:ℝ)^A.card else 0

lemma picks (ha : A ⊆ P) (hb : B ⊆ P) :
    (∑ M ∈ P.powerset, select M A * avoid M B) =
      if Disjoint A B then (2:ℝ)^P.card else 0 := by
  split
  · next hd =>
    let C := P \ (A ∪ B)
    have he : (∑ M ∈ P.powerset, select M A * avoid M B) =
        ∑ M ∈ P.powerset.filter (fun M => A ⊆ M ∧ Disjoint B M),
          ((2:ℝ)^A.card * 2^B.card) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro M _
      by_cases h : A ⊆ M <;> by_cases k : Disjoint B M <;> simp [select,avoid,h,k]
    have hc : C.powerset.image (fun S => A ∪ S) =
        P.powerset.filter (fun M => A ⊆ M ∧ Disjoint B M) := by
      ext M
      simp only [mem_image,mem_filter,mem_powerset]
      constructor
      · rintro ⟨S,hS,rfl⟩
        exact ⟨union_subset ha (hS.trans sdiff_subset),subset_union_left,
          disjoint_union_right.mpr ⟨hd.symm,disjoint_left.mpr (fun x hx hx' =>
            (mem_sdiff.mp (hS hx')).2 (mem_union_right _ hx))⟩⟩
      rintro ⟨hm,h,k⟩
      refine ⟨M \ A,?_,union_sdiff_of_subset h⟩
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hm h₁,fun h' => (mem_union.mp h').elim h₂ (fun hx' =>
        disjoint_left.mp k hx' h₁)⟩
    have hi : Set.InjOn (fun S => A ∪ S) (↑C.powerset : Set Parts) := by
      intro S hs T ht he
      have f : ∀ W ∈ C.powerset, (A ∪ W) \ A = W := by
        intro W hw
        apply Finset.ext
        intro x
        constructor
        · intro hx
          exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
        intro h
        exact mem_sdiff.mpr ⟨mem_union_right _ h,fun hx =>
          (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ hx)⟩
      exact (f S hs).symm.trans ((congrArg (fun W : Parts => W \ A) he).trans (f T ht))
    have hcard : C.card + (A.card+B.card) = P.card := by
      rw [←card_union_of_disjoint hd]
      exact card_sdiff_add_card_eq_card (union_subset ha hb)
    rw [he,←hc,sum_const,nsmul_eq_mul,card_image_of_injOn hi,card_powerset,
      Nat.cast_pow,Nat.cast_ofNat,←pow_add,←pow_add,hcard]
  · next hn =>
    apply sum_eq_zero
    intro M _
    by_cases h : A ⊆ M
    · have h' : ¬Disjoint B M := fun he => hn (he.symm.mono_left h)
      simp [avoid,h']
    simp [select,h]

lemma selected (M A : Parts) : |select M A| ≤ (2:ℝ)^A.card := by
  unfold select
  split <;> simp [abs_of_nonneg,show (0:ℝ) ≤ 2^A.card by positivity]

lemma avoided (M A : Parts) : |avoid M A| ≤ (2:ℝ)^A.card := by
  unfold avoid
  split <;> simp [abs_of_nonneg,show (0:ℝ) ≤ 2^A.card by positivity]

end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
