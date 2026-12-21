import Conjectures.Goldbach.AlreadZetaCompositumC4.Block045
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block034
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block035
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block037

section FileGBPins
/-!
# 带辅助窗的相同试验

正折扣行有独立变量，零折扣行完全保留原信号。
所有列的初段积仍用原逐层分数，额外变量只在信号项生效。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)
  (V : Finset (FinPlace K)) {κ q : ℝ} (hk : 0 < κ) (hq : 0 ≤ q)
  (T : ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (α : D → ℝ)
  {n : ℕ} (hn : 0 < n)

abbrev Pins (n : ℕ) :=
  PowerPrice.Var (P.Assign n) (fun _ : D => Rail N)

def pin_tariff (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (r : Rail N) :=
  r.elim (-(P.discount κ i)) (P.shifted T κ ρ i)

def ratesAt (ρ : D → Fin (N+1) → ℝ) (i : D) (r : Rail N) :=
  r.elim (P.win i).tau (ρ i)

def pin_weight (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ) : P.Pins n → ℝ :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.pin_tariff T κ ρ) n) 0

def pin_params : Params K (P.Pins n) :=
  Exchange.parameters (div_pos hk (Nat.cast_pos.mpr hn)) hq
    (fun σ => P.pin_weight T κ (ρ σ) n) V (P.opening_weight T n)
    (P.closing_weight T α (κ/(1+q)) n)

theorem pin_radius (σ : K →+* ℂ) :
    (P.pin_params V hk hq T ρ α hn).radius σ =
      PowerPrice.extend (P.Assign n) (P.ratesAt (ρ σ)) (PowerPrice.fines P.weight α n (-n)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : 0 < 1 + q := by positivity
  funext j
  cases j with
  | inl a =>
    obtain ⟨i,r⟩ := a
    cases r with
    | none =>
      change ((-(-κ * (P.win i).tau))/n - -(0:ℝ)/n +
        q*(-(0:ℝ)/n - -(0:ℝ)/n))/(κ/n) = (P.win i).tau
      field_simp
      ring
    | some j =>
      change ((P.levels 1 T 0 i j + κ * ρ σ i j)/n -
        P.levels 1 T 0 i j/n +
        q*(P.levels 1 T 0 i j/n - P.levels 1 T 0 i j/n))/(κ/n) = ρ σ i j
      field_simp
      ring
  | inr a =>
    change (0-PowerPrice.fines P.weight α n (κ/(1+q)) a.1 a.2.val +
      q*(0-PowerPrice.fines P.weight α n (κ/(1+q)) a.1 a.2.val))/(κ/n) =
      PowerPrice.fines P.weight α n (-n) a.1 a.2.val
    unfold PowerPrice.fines PowerPrice.charges
    field_simp
    ring

theorem uniform_pins [Fintype D] (σ : K →+* ℂ) (c : ℝ) :
    (P.pin_params V hk hq T ρ (fun i => PowerPrice.alpha c (P.weight i)) hn).radius σ =
      PowerPrice.extend (P.Assign n) (P.ratesAt (ρ σ))
        (fun _ k => -(n:ℝ)*PowerPrice.pen (Real.exp (-2*c)) n k) := by
  rw [pin_radius]
  congr 1
  funext i k
  exact PowerPrice.uniform_fine P.weight P.weight_pos c n (-n) i k

theorem discount_nonpos (hk : 0 < κ) (i : D) : P.discount κ i ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (P.win i).nonneg

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  (e f : K →+* F) {b : ℝ}
  {B C : Type} [CommRing B] [CommRing C]
  (a : F →+* B) (l : D → B)

def mixedNote (x : Packet D X b) (i : D) : B :=
  l i * a (e ((P.win i).x (x i).1)) + a (e (P.win i).d) * a (Seed.value F (x i).2)

def mixedSource (x : P.Assign b) (j : Fin (N+1)) (i : D) : B :=
  l i * a (e (P.carrier true i j x.1)) +
    a (e (P.win i).d) * a (Seed.value F (x.2 ⟨i,j,P.core i⟩))

theorem mixed_head (x : P.Assign b) (j : Fin N) :
    P.mixedSource e a l x j.castSucc = P.mixedNote e a l (P.parcel j x) := by
  funext i
  simp only [mixedSource,carrier,ite_true,Fin.lastCases_castSucc,mixedNote,parcel]

theorem mixed_last (x : P.Assign b) (i : D) :
    P.mixedSource e a l x (Fin.last N) i =
      a (e (P.win i).d) * a (Seed.value F (x.2 ⟨i,Fin.last N,P.core i⟩)) := by
  simp [mixedSource,carrier]

theorem map_mixed (h : B →+* C) (x : P.Assign b) (j : Fin (N+1)) :
    h ∘ P.mixedSource e a l x j = P.mixedSource e (h.comp a) (h ∘ l) x j := by
  funext i
  simp only [Function.comp_apply,mixedSource,map_add,map_mul,RingHom.comp_apply]

variable [Fintype D]

theorem mixed_eq [Fintype J] (j : Fin N) (i : D) {x y : P.Assign b}
    (h : (P.rigEnv b).rel (P.win i).cut.I x y) :
    P.mixedNote e a l (P.parcel j x) i = P.mixedNote e a l (P.parcel j y) i ∧
    P.echo f (P.parcel j x) i = P.echo f (P.parcel j y) i := by
  have hs := (P.win i).typed (h.1 (P.page i j))
  have hn := h.2 ⟨i,j.castSucc,P.core i⟩ (P.win i).cut.le
  simp only [mixedNote,echo,parcel,hs,hn,true_and]

namespace Bank
variable (U : Bank D N F) (g : Part D N F →+* B) (u : B)

def mixedValue (j : Fin N) (i : D) (r : Packet D X b) :=
  U.revise P g u j i (P.mixedNote e a l r) (a ∘ P.echo f r)

def chord (x : P.Assign b) (j : Fin (N+1)) (i : D) :=
  U.stream P g u (fun j => P.mixedSource e a l x j) (fun j => a ∘ P.reflected f x j) j i

def receiver (i : D) (x : P.Assign b) :=
  g (V i 0) * U.chord P e f a l g u x 0 i

theorem map_chord (h : B →+* C) (x : P.Assign b) (j : Fin (N+1)) (i : D) :
    h (U.chord P e f a l g u x j i) =
    U.chord P e f (h.comp a) (h ∘ l) (h.comp g) (h u) x j i := by
  rw [chord,map_stream,chord]
  simp only [map_mixed]
  <;> rfl

theorem map_receiver (h : B →+* C) (i : D) (x : P.Assign b) :
    h (U.receiver P e f a l g u i x) =
    U.receiver P e f (h.comp a) (h ∘ l) (h.comp g) (h u) i x := by
  rw [receiver,map_mul,map_chord]
  rfl

theorem last_chord (x : P.Assign b) (i : D) :
    U.chord P e f a l g u x (Fin.last N) i =
      a (e (P.win i).d) * a (Seed.value F (x.2 ⟨i,Fin.last N,P.core i⟩)) := by
  rw [chord,end_stream,mixed_last]

theorem chord_step (x : P.Assign b) (j : Fin N) (i : D) :
    U.chord P e f a l g u x j.castSucc i =
      P.mixedNote e a l (P.parcel j x) i +
      U.mixedValue P e f a l g u j i (P.parcel j x) +
      ∑ k, U.via P g u j i k * U.chord P e f a l g u x j.succ k := by
  rw [chord,step_stream,jump,P.mixed_head]
  rfl

theorem chord_original (i : D) (x : P.Assign b) :
    U.receiver P e f a l g 0 i x =
      ∑ j, headProd g i j * P.mixedSource e a l x j i := by
  rw [receiver,chord,original]

variable [Fintype J]

theorem mixed_typed (j : Fin N) (i : D) :
    (P.rigEnv b).Typed (P.win i).cut.I
      (fun x => U.mixedValue P e f a l g u j i (P.parcel j x)) := by
  intro x y h
  change U.mixedValue P e f a l g u j i (P.parcel j x) = U.mixedValue P e f a l g u j i (P.parcel j y)
  rw [mixedValue,mixedValue,revise,revise]
  refine congrArg (u * ·) (sum_congr rfl fun k _ => ?_)
  split
  next he =>
    have ha : (P.rigEnv b).rel (P.win k).cut.I x y := by rw [he];exact h
    obtain ⟨hp,hq⟩ := P.mixed_eq e f a l j k ha
    simp only [Function.comp_apply,hp,hq]
  rfl

theorem chord_typed (j : Fin (N+1)) (i : D) :
    (P.rigEnv b).Typed (P.win i).cut.I (fun x => U.chord P e f a l g u x j i) := by
  revert i
  induction j using Fin.reverseInduction with
  | last =>
    intro i x y h
    change U.chord P e f a l g u x (Fin.last N) i = U.chord P e f a l g u y (Fin.last N) i
    rw [last_chord,last_chord,h.2 ⟨i,Fin.last N,P.core i⟩ (P.win i).cut.le]
  | cast j ih =>
    intro i x y h
    change U.chord P e f a l g u x j.castSucc i = U.chord P e f a l g u y j.castSucc i
    have hh := U.mixed_typed P e f a l g u j i h
    dsimp only at hh
    rw [chord_step,chord_step,(P.mixed_eq e f a l j i h).1,hh]
    refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
    by_cases hc : P.connected j i k
    · have ha : (P.rigEnv b).rel (P.win k).cut.I x y := by rw [hc.1];exact h
      have hk := ih k ha
      dsimp only at hk
      rw [hk]
    rw [via,ite_eq_right hc,zero_mul,zero_mul]

end Bank
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (P : Mux K A J D N) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

def pinWire (F : Type) [Field F] (n : ℕ) :
    Part D N F →+* MvPolynomial (Extra (P.Pins n)) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun a => edge (.inl ⟨a.1,some a.2⟩))

def pinZero (n : ℕ) (i : D) : P.Pins n := .inl ⟨i,some 0⟩

theorem pinWire_var (n : ℕ) (i : D) (j : Fin (N+1)) :
    P.pinWire F n (Bank.V i j) = edge (.inl ⟨i,some j⟩) := by
  rw [pinWire,Bank.V,MvPolynomial.eval₂Hom_X']

variable (U : Bank D N F) (e f : K →+* F) (n : ℕ)

def extraPin (i : D) : MvPolynomial (Extra (P.Pins n)) F :=
  if (P.win i).tau = 0 then 1 else edge (.inl ⟨i,none⟩)

theorem extra_close (i : D) :
    close (P.extraPin (F := F) n i) =
      if (P.win i).tau = 0 then 1 else MvPolynomial.X (.inl ⟨i,none⟩) := by
  unfold extraPin
  split
  · exact map_one _
  exact close_edge _

def Bank.branch (x : P.Assign n) (j : Fin (N+1)) (i : D) :=
  U.chord P e f MvPolynomial.C (P.extraPin n) (P.pinWire F n) (knob (P.Pins n) F) x j i

def Bank.pinlet (i : D) (x : P.Assign n) := U.branch P e f n x 0 i

def Bank.pinned (i : D) (x : P.Assign n) :=
  U.receiver P e f MvPolynomial.C (P.extraPin n) (P.pinWire F n) (knob (P.Pins n) F) i x

theorem Bank.pinned_eq :
    U.pinned P e f n = carriers (P.pinZero n) (U.pinlet P e f n) := by
  funext i x
  rw [Bank.pinned,Bank.receiver,P.pinWire_var]
  rfl

variable (T : ℝ)

def entrySignal (i : D) (x : P.Assign n) : MvPolynomial (P.Pins n) F :=
  (P.rig e 1 T true n).signal MvPolynomial.C
    (PowerPrice.monomial P.rail (PowerPrice.sig MvPolynomial.X)) i x

theorem pin_prod (i : D) (j : Fin (N+1)) (a : Option (P.Piece i)) :
    PowerPrice.monomial P.rail
      (PowerPrice.sig (MvPolynomial.X : P.Pins n → MvPolynomial (P.Pins n) F)) i (j,a) =
    Bank.headProd (close.comp (P.pinWire F n)) i j *
      if a.isSome then 1 else close (P.extraPin n i) := by
  rw [P.rail_product]
  congr 1
  · rw [factorsAt,Bank.headProd]
    refine prod_congr rfl fun k _ => ?_
    rw [RingHom.comp_apply,pinWire_var,close_edge]
    rfl
  · rw [P.extra_close]
    cases a <;> simp [PowerPrice.sig]

set_option maxHeartbeats 1200000 in
theorem Bank.pins_specialize (h₂ : ∀ i (a : P.Piece i), a = P.core i) (i : D) (x : P.Assign n) :
    close (U.pinned P e f n i x) = P.entrySignal e n T i x := by
  rw [Bank.pinned,Bank.map_receiver,close_knob,Bank.chord_original,entrySignal,
    PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,sum_eq_single_of_mem (P.core i) (mem_univ _)
    (fun a _ ha => (ha (h₂ i a)).elim)]
  rw [P.pin_prod,P.pin_prod]
  let h := Bank.headProd (close.comp (P.pinWire F n)) i j
  change h * P.mixedSource e (close.comp MvPolynomial.C) (close ∘ P.extraPin n) x j i =
    h * close (P.extraPin n i) * MvPolynomial.C (e (P.carrier true i j x.1)) +
      h * 1 * MvPolynomial.C (e (P.win i).d * Seed.value F (x.2 ⟨i,j,P.core i⟩))
  simp only [mixedSource,RingHom.comp_apply,Function.comp_apply,close,
    MvPolynomial.eval₂Hom_C,map_mul]
  ring

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Finset Filter NumberField
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (P : Mux K A J D N) {F B : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field B]
  (U : Bank D N F) (e f : K →+* F)
  (a : Arena F B) (T κ M : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ)

def pinWeight : Extra (P.Pins n) → ℝ := put (P.pin_weight T κ ρ n) (-(κ/n*M))

def pinAxis (d : Axis D N) :=
  a.x (P.pinWeight T κ M ρ n) (.inl (.inl ⟨d.1,some d.2⟩))

def selector (i : D) :=
  if (P.win i).tau = 0 then (1:B) else a.x (P.pinWeight T κ M ρ n) (.inl (.inl ⟨i,none⟩))

def pinDial := a.x (P.pinWeight T κ M ρ n) (.inr ())

def pinPoint : Part D N F →+* B :=
  MvPolynomial.eval₂Hom a.emb (P.pinAxis a T κ M ρ n)

theorem pinPoint_eval :
    (a.eval (P.pinWeight T κ M ρ n)).comp (P.pinWire F n) = P.pinPoint a T κ M ρ n := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply,pinWire,MvPolynomial.eval₂Hom_C,Arena.eval_C,pinPoint,MvPolynomial.eval₂Hom_C]
  · intro j
    rw [RingHom.comp_apply,pinWire,MvPolynomial.eval₂Hom_X',edge,Arena.eval_X,
      pinPoint,MvPolynomial.eval₂Hom_X']
    rfl

theorem extra_eval :
    a.eval (P.pinWeight T κ M ρ n) ∘ P.extraPin n = P.selector a T κ M ρ n := by
  funext i
  rw [Function.comp_apply,extraPin,selector]
  split
  · exact map_one _
  rw [edge,Arena.eval_X]

theorem selector_av {p : PriceAt B} (ha : a.Generic p) (i : D) :
    p.av (P.selector a T κ M ρ n i) = exp (-((-P.discount κ i)/n)) := by
  rw [selector]
  split
  next ht => simp [discount,ht]
  rw [ha.av_x]
  rfl

theorem selector_small {p : PriceAt B} (ha : a.Generic p) (hk : 0 < κ) (i : D) :
    p.av (P.selector a T κ M ρ n i) ≤ 1 := by
  rw [P.selector_av _ _ _ _ _ _ ha]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (neg_nonneg.mpr (P.discount_nonpos hk i)) (Nat.cast_nonneg _)))

theorem Bank.pin_eval (i : D) (x : P.Assign n) :
    a.eval (P.pinWeight T κ M ρ n) (U.pinned P e f n i x) =
      U.receiver P e f a.emb (P.selector a T κ M ρ n) (P.pinPoint a T κ M ρ n) (1-P.pinDial a T κ M ρ n) i x := by
  have he : (a.eval (P.pinWeight T κ M ρ n)).comp MvPolynomial.C = a.emb :=
    RingHom.ext fun x => a.eval_C _ x
  rw [Bank.pinned,Bank.map_receiver,pinPoint_eval,he,extra_eval,knob,map_sub,map_one,Arena.eval_X]
  rfl

theorem pinAxis_av {p : PriceAt B} (ha : a.Generic p) (i : D) (j : Fin (N+1)) :
    p.av (P.pinAxis a T κ M ρ n ⟨i,j⟩) = exp (-(P.shifted T κ ρ i j/n)) := by
  rw [pinAxis,ha.av_x]
  rfl

theorem pinPoint_av {p : PriceAt B} (ha : a.Generic p) (i : D) (j : Fin (N+1)) :
    p.av (P.pinPoint a T κ M ρ n (Bank.V i j)) = exp (-(P.shifted T κ ρ i j/n)) := by
  rw [pinPoint,Bank.V,MvPolynomial.eval₂Hom_X']
  exact P.pinAxis_av a T κ M ρ n ha i j

theorem pinDial_av {p : PriceAt B} (ha : a.Generic p) :
    p.av (P.pinDial a T κ M ρ n) = exp ((κ*M+1-1)/n) := by
  rw [pinDial,ha.av_x]
  change exp (- -(κ/n*M)) = _
  rw [neg_neg,add_sub_cancel_right,div_mul_eq_mul_div]

variable {P e T κ M ρ} {S : Gauss.PriceSystem e} {d : ℝ}

def Bank.OnPins (P : Mux K A J D N) (U : Bank D N F) (S : Gauss.PriceSystem e)
    (T κ M d : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ) (p : PriceAt S.B) :=
  Bank.Rated P U p n (P.pinPoint S.arena T κ M ρ n)
    (1-P.pinDial S.arena T κ M ρ n) T κ (κ*M+1) d ρ

theorem Bank.on_cold (S : Gauss.PriceSystem e) {n : ℕ} (hn : 0 < n)
    (hE : P.Separated T κ (κ*M+1) ρ d) (hd : 0 ≤ d) (hm : 0 ≤ κ*M) :
    U.OnPins P S T κ M d ρ n S.cold := by
  have hb : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw := P.pinAxis_av S.arena T κ M ρ n S.generic_cold
  refine U.rated hE hd hb hw (le_add_of_nonneg_left hm)
    (P.pinDial_av S.arena T κ M ρ n S.generic_cold) ?_
  refine U.small_of_constants _ ?_ hb _ (Bank.unit_vars hE hd hb hw)
  intro c
  rw [S.cold_emb]
  by_cases he : c = 0
  · rw [he,map_zero]; exact zero_le_one
  exact (trivAV_eq_one he).le

theorem Bank.on_zoom [Algebra.IsAlgebraic ℚ F] (Z : Zoom S) (v : FinPlace K)
    (hE : P.Separated T κ (κ*M+1) ρ d) (hd : 0 ≤ d) (hm : 0 ≤ κ*M) :
    ∀ᶠ k in Z.U, U.OnPins P S T κ M d ρ (Z.b k) (S.lab (Z.cold v k)) := by
  filter_upwards [U.small_eventually (Z.coldLab v) S.arena.emb] with k hf
  have ha := S.generic_lab (Z.cold v k)
  have hw := P.pinAxis_av S.arena T κ M ρ (Z.b k) ha
  exact U.rated hE hd (Z.b_pos_real k) hw (le_add_of_nonneg_left hm)
    (P.pinDial_av S.arena T κ M ρ (Z.b k) ha) (hf _ (Bank.unit_vars hE hd (Z.b_pos_real k) hw))

variable (P e)

theorem source_size {p : PriceAt B} {l : D → B} (hl : ∀ i, p.av (l i) ≤ 1)
    (x : P.Assign n) (j : Fin (N+1)) (i : D) :
    p.av (P.mixedSource e a.emb l x j i) ≤ 1 := by
  have he (z : 𝓞 K) : p.av (a.emb (e z)) ≤ 1 :=
    abv_le_one_of_isIntegral p.ultra ((z.prop.map e.toIntAlgHom).map a.emb.toIntAlgHom)
  have hs (z : Seed n) : p.av (a.emb (Seed.value F z)) ≤ 1 :=
    abv_le_one_of_isIntegral p.ultra ((Seed.value_integral ..).map a.emb.toIntAlgHom)
  unfold mixedSource
  refine (p.ultra ..).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_one₀ (hl i) (p.av.nonneg _) (he _)
  rw [map_mul]
  exact mul_le_one₀ (he _) (p.av.nonneg _) (hs _)

theorem note_size {p : PriceAt B} {l : D → B} (hl : ∀ i, p.av (l i) ≤ 1)
    (x : Packet D X n) (i : D) : p.av (P.mixedNote e a.emb l x i) ≤ 1 := by
  have he (z : 𝓞 K) : p.av (a.emb (e z)) ≤ 1 :=
    abv_le_one_of_isIntegral p.ultra ((z.prop.map e.toIntAlgHom).map a.emb.toIntAlgHom)
  have hs (z : Seed n) : p.av (a.emb (Seed.value F z)) ≤ 1 :=
    abv_le_one_of_isIntegral p.ultra ((Seed.value_integral ..).map a.emb.toIntAlgHom)
  unfold mixedNote
  refine (p.ultra ..).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_one₀ (hl i) (p.av.nonneg _) (he _)
  rw [map_mul]
  exact mul_le_one₀ (he _) (p.av.nonneg _) (hs _)

variable {P e U n} {p : PriceAt S.B}
  (H : U.OnPins P S T κ M d ρ n p)
  (hl : ∀ i, p.av (P.selector S.arena T κ M ρ n i) ≤ 1)
include H hl

theorem Bank.OnPins.pin_inside (x : P.Assign n) (j : Fin (N+1)) (i : D) :
    p.av (U.chord P e f S.arena.emb (P.selector S.arena T κ M ρ n) (P.pinPoint S.arena T κ M ρ n)
      (1-P.pinDial S.arena T κ M ρ n) x j i) ≤ 1 := by
  unfold Bank.OnPins at H
  exact H.stream_bounded _ _
    (P.source_size e S.arena n hl x)
    (fun j i => abv_le_one_of_isIntegral p.ultra
      ((P.echo_int f (P.parcel j x) i).map S.arena.emb.toIntAlgHom)) j i

theorem Bank.OnPins.pin_sound (i : D) (x : P.Assign n) :
    p.av (S.arena.eval (P.pinWeight T κ M ρ n) (U.pinned P e f n i x)) ≤ 1 := by
  rw [Bank.pin_eval]
  unfold Bank.OnPins at H
  exact H.carrier_bound _ _
    (P.source_size e S.arena n hl x)
    (fun j i => abv_le_one_of_isIntegral p.ultra
      ((P.echo_int f (P.parcel j x) i).map S.arena.emb.toIntAlgHom)) i

theorem Bank.OnPins.pin_score (j : Fin N) (i : D) (r : Packet D X n) :
    Grade p n d (U.mixedValue P e f S.arena.emb (P.selector S.arena T κ M ρ n) (P.pinPoint S.arena T κ M ρ n)
      (1-P.pinDial S.arena T κ M ρ n) j i r) := by
  unfold Bank.OnPins at H
  exact H.revise_grade j i _ _
    (P.note_size e S.arena n hl r)
    (fun i => abv_le_one_of_isIntegral p.ultra ((P.echo_int f r i).map S.arena.emb.toIntAlgHom))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

/-!
# 同一个带折扣的混列读数实现价格上限

无穷处的附加变量在零尺度模型中对信号产生匹配的约化。
折扣严格时由范数界给出整性，零折扣时该系数恒等于一。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Sensor.Ridge Gauss OAI.NumberTheory.Transcendence.Arith
open Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e}

structure Session (P : Mux K A J D N) (Z : Zoom S) (v : FinPlace K)
    (T κ M : ℝ) (ρ : D → Fin (N+1) → ℝ) where
  U : Bank D N F
  f : K →+* F
  hk : 0 < κ
  ok : (P.marked v (P.discount κ)).OK T
  plan : (P.scene v).ArrayPlan
  ranks : ∀ i, (plan.G i).R = κ*M+1 ∧ (plan.G i).rank = P.position (κ*M+1) i
  sep : P.Separated T κ (κ*M+1) ρ (plan.d+1)
  price : 0 ≤ κ*M

namespace Session
variable {P : Mux K A J D N} {Z : Zoom S} {v : FinPlace K} {T κ M : ℝ}
  {ρ : D → Fin (N+1) → ℝ}
  (C : P.Session Z v T κ M ρ)

abbrev run := P.ticketRun v (P.discount κ) Z C.ok

def carry (i : D) (j : Fin (N+1)) (k : Z.I) (x : P.Assign (Z.b k)) :=
  C.U.chord P e C.f S.arena.emb (P.selector S.arena T κ M ρ (Z.b k)) (P.pinPoint S.arena T κ M ρ (Z.b k))
    (1 - P.pinDial S.arena T κ M ρ (Z.b k)) x j i

def tx (i : D) (j : Fin N) (a : D) (k : Z.I) :=
  C.U.via P (P.pinPoint S.arena T κ M ρ (Z.b k)) (1 - P.pinDial S.arena T κ M ρ (Z.b k)) j i a

def rawLocal (i : D) (j : Fin N) (k : Z.I) (x : Packet D X (Z.b k)) :=
  C.U.mixedValue P e C.f S.arena.emb (P.selector S.arena T κ M ρ (Z.b k)) (P.pinPoint S.arena T κ M ρ (Z.b k))
    (1 - P.pinDial S.arena T κ M ρ (Z.b k)) j i x

def readLocal (i : D) (j : Fin N) (k : (Z.coldLab v).ι) (x : C.run.Bundle k) :=
  (Z.coldLab v).red k ((show (Z.coldLab v).B from C.rawLocal i j k.1 x) /
    (show (Z.coldLab v).B from (Z.coldLab v).chip C.plan.d k.1))

def response (i : D) (j : Fin (N+1)) : C.run.Tone :=
  fun k x => (Z.coldLab v).red k (C.carry i j k.1 x)

theorem read_typed (i : D) (j : Fin N) (k : (Z.coldLab v).ι) :
    (C.run.env k).Typed (P.win i).cut.I (fun x => C.readLocal i j k (C.run.bundle j k x)) := by
  intro x y h
  have hh := C.U.mixed_typed P e C.f S.arena.emb (P.selector S.arena T κ M ρ (Z.b k.1)) (P.pinPoint S.arena T κ M ρ (Z.b k.1))
    (1-P.pinDial S.arena T κ M ρ (Z.b k.1)) j i h
  exact congrArg (fun a : (Z.coldLab v).B => (Z.coldLab v).red k
    (a / (show (Z.coldLab v).B from (Z.coldLab v).chip C.plan.d k.1))) hh

theorem carry_typed (i : D) (j : Fin (N+1)) (k : (Z.coldLab v).ι) :
    (C.run.env k).Typed (P.win i).cut.I (C.carry i j k.1) :=
  C.U.chord_typed P e C.f _ _ _ _ j i

theorem shape : P.Separated T κ (κ*M+1) ρ C.plan.d := by
  refine ⟨C.sep.nonneg,?_,C.sep.gap⟩
  intro i j
  exact (add_le_add (lt_add_one _).le le_rfl).trans (C.sep.high i j)

theorem connected_tx (i : D) (j : Fin N) (a : D) (h : C.tx i j a ≠ 0) :
    P.connected j i a := by
  by_contra hn
  apply h
  funext k
  rw [tx,Bank.via,ite_eq_right hn,Pi.zero_apply]

variable [Algebra.IsAlgebraic ℚ F]

theorem rated :
    ∀ᶠ k in Z.U, C.U.OnPins P S T κ M (C.plan.d+1) ρ (Z.b k) (S.lab (Z.cold v k)) :=
  C.U.on_zoom Z v C.sep (add_nonneg C.plan.pos.le zero_le_one) C.price

theorem tx_weak (i : D) (j : Fin N) (a : D) :
    (Z.coldLab v).Weak (C.tx i j a) (P.allowance T κ (κ*M+1) ρ j i a) := by
  filter_upwards [C.rated] with k hk
  unfold Bank.OnPins at hk
  exact hk.via_grade j i a

theorem tx_signal (i : D) (j : Fin N) (a : D) (h : C.tx i j a ≠ 0) :
    (P.win a).cut = (P.win i).cut ∧ ∃ d : ℝ, 0 < d ∧ (Z.coldLab v).Weak (C.tx i j a) d ∧
      (C.plan.G i).tariff (C.plan.G a) (accum κ ρ i) (accum κ ρ a) T j ≤ d := by
  have hc := C.connected_tx i j a h
  exact ⟨hc.1,channel_ok C.ranks C.shape hc.2 (C.tx_weak i j a)⟩

theorem tx_member : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U,
    ∀ i j a, C.tx i j a k.1 ∈ ((Z.coldLab v).lab k.1).S k.2 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun a =>
    (C.tx_weak i j a).reduces (C.plan.pos.trans_le (C.shape.low j i a))

theorem local_match : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U, ∀ i j x,
    (Z.coldLab v).Match k (C.rawLocal i j k.1 x)
      ((Z.coldLab v).red k ((Z.coldLab v).chip C.plan.d k.1) * C.readLocal i j k x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (Z.coldLab v).split_chip C.plan.pos (C.rawLocal i j) ?_
  filter_upwards [C.rated] with k hk
  exact fun x => hk.pin_score C.f
    (P.selector_small S.arena T κ M ρ (Z.b k) (S.generic_lab (Z.cold v k)) C.hk) j i x

def pin (_C : P.Session Z v T κ M ρ) (i : D) (k : Z.I) :=
  P.selector S.arena T κ M ρ (Z.b k) i

theorem pin_weak (i : D) : (Z.coldLab v).Weak (C.pin i) (-P.discount κ i) := by
  refine Eventually.of_forall fun k => le_of_eq ?_
  exact P.selector_av S.arena T κ M ρ (Z.b k) (S.generic_lab (Z.cold v k)) i

theorem pin_member : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U,
    ∀ i, C.pin i k.1 ∈ ((Z.coldLab v).lab k.1).S k.2 := by
  refine eventually_all.mpr fun i => ?_
  rcases (P.win i).nonneg.eq_or_lt with he|he
  · refine Eventually.of_forall fun k => ?_
    have hp : C.pin i k.1 = 1 := by
      change P.selector S.arena T κ M ρ (Z.b k.1) i = 1
      rw [selector,if_pos he.symm]
    exact hp.symm ▸ one_mem (((Z.coldLab v).lab k.1).S k.2)
  have hp : 0 < -P.discount κ i := by
    rw [discount,neg_mul,neg_neg]
    exact mul_pos C.hk he
  exact (C.pin_weak i).reduces hp

def expanded (i : D) : Fin (N+1) → C.run.Tone :=
  Fin.lastCases (C.run.lastSeed i) (fun j => C.run.rootSignal (C.pin i) i j +
    C.run.bump j ((Z.coldLab v).chip C.plan.d) (C.readLocal i j) +
    C.run.combine (C.tx i j) (fun a => C.response a j.succ))

theorem note_match {k : (Z.coldLab v).ι}
    (hs : ∀ x : Seed (Z.b k.1:ℝ), (Z.coldLab v).Match k (S.arena.emb (Seed.value F x))
      ((Z.coldLab v).red k (S.arena.emb (Seed.value F x))))
    (hl : ∀ i, C.pin i k.1 ∈ ((Z.coldLab v).lab k.1).S k.2)
    (i : D) (j : Fin N) (x : C.run.Data k) :
    (Z.coldLab v).Match k (P.mixedNote e S.arena.emb (P.selector S.arena T κ M ρ (Z.b k.1)) (P.parcel j x) i)
      (C.run.rootSignal (C.pin i) i j k x) := by
  let L := Z.coldLab v
  let z := (P.win i).x (x.1 (P.page i j))
  have hw : L.Match k (S.arena.emb (e z)) (L.glob k z) :=
    ⟨L.emb_mem z _ _,L.red_emb ..⟩
  have hd : L.Match k (S.arena.emb (e (P.win i).d)) (L.glob k (P.win i).d) :=
    ⟨L.emb_mem (P.win i).d _ _,L.red_emb ..⟩
  exact ((ScaledModel.Match.of_mem (L := L) (k := k) (hl i)).mul hw).add
    (hd.mul (hs (x.2 ⟨i,j.castSucc,P.core i⟩)))

set_option maxHeartbeats 1400000 in
theorem reduces : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U, ∀ j i x,
    (Z.coldLab v).Match k (C.carry i j k.1 x) (C.expanded i j k x) := by
  filter_upwards [C.tx_member,C.local_match,C.pin_member,
    (Z.coldLab v).seed_mem S.arena.emb (fun k => Z.b k)] with k ht hc hl hs
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    intro i x
    unfold carry expanded
    erw [Bank.last_chord,Fin.lastCases_last]
    have hd : (Z.coldLab v).Match k (S.arena.emb (e (P.win i).d))
        ((Z.coldLab v).glob k (P.win i).d) :=
      ⟨(Z.coldLab v).emb_mem (P.win i).d _ _,(Z.coldLab v).red_emb ..⟩
    exact hd.mul (hs (x.2 ⟨i,Fin.last N,P.core i⟩))
  | cast j ih =>
    intro i x
    unfold carry expanded
    erw [Bank.chord_step,Fin.lastCases_castSucc,Pi.add_apply,Pi.add_apply]
    refine ((C.note_match hs hl i j x).add (hc i j (P.parcel j x))).add ?_
    unfold Schedule.Run.combine
    refine ScaledModel.Match.all fun a => ?_
    exact (ScaledModel.Match.of_mem (L := Z.coldLab v) (k := k) (ht i j a)).mul
      (ScaledModel.Match.of_mem (L := Z.coldLab v) (k := k) (ih a x).1)

theorem represented (i : D) (j : Fin (N+1)) :
    ∀ᶠ k in (Z.coldLab v).U, C.response i j k = C.expanded i j k :=
  C.reduces.mono fun _ hk => funext fun x => (hk j i x).2

def play : C.run.Act C.plan (accum κ ρ) where
  y := C.response
  typed i j := Eventually.of_forall fun k x y h =>
    congrArg ((Z.coldLab v).red k) (C.carry_typed i j k h)
  u := C.pin
  cut := P.discount_nonpos C.hk
  weak := C.pin_weak
  c _ _ := (Z.coldLab v).chip C.plan.d
  f := C.readLocal
  move := C.tx
  local_price _ _ := (Z.coldLab v).chip_weak _
  typed_f i j := Eventually.of_forall (C.read_typed i j)
  toll := C.tx_signal
  end_eq i := by
    filter_upwards [C.represented i (Fin.last N)] with k h
    rw [h,expanded,Fin.lastCases_last]
  step_eq i j := by
    filter_upwards [C.represented i j.castSucc] with k h
    rw [h,expanded,Fin.lastCases_castSucc]
    rfl

def leadEdge (_C : P.Session Z v T κ M ρ) (i : D) (k : Z.I) :=
  P.pinPoint S.arena T κ M ρ (Z.b k) (Bank.V i 0)

include C in
theorem lead_pos (i : D) :
    0 < Schedule.Run.lead (accum κ ρ) (P.scene v) T i := by
  rw [center]
  exact (add_pos_of_pos_of_nonneg (add_pos C.plan.pos one_pos) C.sep.nonneg).trans_le
    (C.sep.high i 0)

def lift : C.play.Lift where
  u := C.leadEdge
  inside i := C.carry i 0
  positive := C.lead_pos
  size i := by
    refine Eventually.of_forall fun k => ?_
    rw [center]
    exact P.pinPoint_av S.arena T κ M ρ (Z.b k) (S.generic_lab (Z.cold v k)) i 0
  good i := C.reduces.mono fun k hk => ⟨C.carry_typed i 0 k,fun x => (hk 0 i x).1⟩
  actual _ := Eventually.of_forall fun _ => rfl

theorem pinned_eq (i : D) (k : Z.I) (x : P.Assign (Z.b k)) :
    C.lift.output i k x = S.arena.eval (P.pinWeight T κ M ρ (Z.b k))
      (C.U.pinned P e C.f (Z.b k) i x) := by
  rw [Bank.pin_eval]
  rfl

end Session
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

/-!
# 从实际混列到共同价

同一张系数表同时进入零尺度模型的读数和无穷处的矩阵。
变形的价格按原试验直接相减，并在所有嵌入上同时取到误差界。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.PriceSystem e}
  (P : Mux K A J D N) (Z : Zoom S)
  (U : (K →+* ℂ) → Bank D N F) (f : (K →+* ℂ) → K →+* F)
  (T κ : ℝ) (M : (K →+* ℂ) → ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ)

def receivers (e : K →+* F) (n : ℕ) (σ : K →+* ℂ) :=
  (U σ).pinned P e (f σ) n

def pinWeights (n : ℕ) (σ : K →+* ℂ) := P.pinWeight T κ (M σ) (ρ σ) n

section
variable [∀ n : ℕ, Fintype (P.Assign n)]

def pinChange (S : Gauss.PriceSystem e) (n : ℕ) :=
  Exchange.change (P.extended_trial T e n) (P.receivers U f e n)
    (P.opening_weight T n) (P.pinWeights T κ M ρ n) S

set_option maxHeartbeats 1100000 in
theorem Session.reading {v : FinPlace K} (σ : K →+* ℂ)
    (C : P.Session Z v T κ (M σ) (ρ σ)) (hu : C.U = U σ) (hf : C.f = f σ) :
    Exchange.raw (ν := P.Pins) (X := fun n => P.Assign n) Z (P.extended_trial T e)
      (P.receivers U f e) (P.pinWeights T κ M ρ) v σ = C.run.heard C.lift.output := by
  have he : C.lift.output = fun i k x => S.arena.eval (P.pinWeights T κ M ρ (Z.b k) σ)
      (P.receivers U f e (Z.b k) σ i x) := by
    funext i k x
    refine (C.pinned_eq i k x).trans ?_
    rw [hu,hf]
    rfl
  rw [he]
  rfl

variable [Profiles] [Bose] [Costs] (v : FinPlace K) (hs : S.Valid) (hf : SensorFormula)
  (ht : ∀ i k, P.start i = P.start k) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
  (hm : ∀ σ, 0 ≤ κ * M σ) (hk : 0 < κ)

include v hs hf ht hw hm hk

set_option maxHeartbeats 1300000 in
theorem pinChange_le {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ σ,
      Asymptotic.mk Z.U (fun j => P.pinChange U f T κ M ρ S (Z.b j) σ) ≤
        const Z.U (Goldbach.Arithmetic.Cascade.raiseBy P Z v (P.discount κ) - κ*P.rebate (ρ σ) + ε) ∧
      ∀ n : ℕ, 0 < n → ∀ i x, S.cold.av (S.arena.eval (P.pinWeights T κ M ρ n σ)
        (P.receivers U f e n σ i x)) ≤ 1 := by
  refine eventually_all.mpr fun σ => ?_
  obtain ⟨L,hL⟩ := P.setup v ht hw (add_nonneg (hm σ) zero_le_one)
  filter_upwards [(P.marked v (P.discount κ)).eventually_ok,
    P.separated κ (ρ σ) (add_nonneg (hm σ) zero_le_one) (L.d+1),
    P.lowered_gain v (P.discount κ) Z hs hf L κ (ρ σ) he] with T ho hd hg
  let C : P.Session Z v T κ (M σ) (ρ σ) := ⟨U σ,f σ,hk,ho,L,hL,hd,hm σ⟩
  constructor
  · refine (Exchange.change_le (ν := P.Pins) (X := fun n => P.Assign n)
      Z (P.extended_trial T e) (P.receivers U f e) (P.opening_weight T)
      (P.pinWeights T κ M ρ) hs v σ ?_).trans ?_
    · filter_upwards [C.rated] with j hj
      exact hj.pin_sound (f σ)
        (P.selector_small S.arena T κ (M σ) (ρ σ) (Z.b j) (S.generic_lab (Z.cold v j)) hk)
    · rw [Session.reading P Z U f T κ M ρ σ C rfl rfl]
      exact hg ho C.play C.lift
  · intro n hn
    exact ((U σ).on_cold S hn hd (add_nonneg L.pos.le zero_le_one) (hm σ)).pin_sound (f σ)
      (P.selector_small S.arena T κ (M σ) (ρ σ) n S.generic_cold hk)

end
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.PriceSystem e}
  (P : Mux K A J D N) (Z : Zoom S) (V : Finset (FinPlace K))
  (U : (K →+* ℂ) → Bank D N F) (f : (K →+* ℂ) → K →+* F)
  {κ : ℝ} (hk : 0 < κ) (M : (K →+* ℂ) → ℝ)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (α : D → ℝ) (B : ℝ)

def pinMatrices (S : Gauss.PriceSystem e) : Prop :=
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop, ∀ q : ℝ, ∀ hq : 0 ≤ q, ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (G : (K →+* ℂ) → (P.extended_trial T e n).MatrixCoeff)
      (L W : (K →+* ℂ) → ℝ) (sign : Y → P.Pins n → Bool),
      (P.extended_trial T e n).Bounds e (P.pin_params V hk hq T ρ α hn) G M L W sign ∧
      (∀ σ x j, Deform.close (G σ x j) = (P.extended_trial T e n).gears.coeff x j) ∧
      (∀ σ j, (fun x => G σ x j) ∈ envelope S.arena S.cold (P.pinWeights T κ M ρ n σ)
        (P.receivers U f e n σ)) ∧
      (𝔼 σ, L σ) ≤ n*(B+δ)

set_option maxHeartbeats 1700000 in
theorem attain_pins (v : FinPlace K) (hs : S.Valid)
    (ht : ∀ i k, P.start i = P.start k) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hm : ∀ σ, 0 ≤ κ * M σ) (h : P.pinMatrices V U f hk M ρ α B S) :
    P.ExtendedRuns Z V κ α (fun σ => Goldbach.Arithmetic.Cascade.raiseBy P Z v (P.discount κ) - κ*P.rebate (ρ σ)) B := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : Profiles := profiles
  have hf : SensorFormula := fun Q => sensorFormula Q
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  intro ε he
  filter_upwards [P.pinChange_le Z U f κ M ρ v hs hf ht hw hm hk he,
    h (ε/κ) (div_pos he hk)] with T hc hT
  intro q hq
  refine ⟨P.pinChange U f T κ M ρ S,fun n => n*(B+ε/κ),fun σ => (hc σ).1,?_,?_⟩
  · rw [← mk_const,mk_le]
    intro η hη
    refine Eventually.of_forall fun j => le_trans (le_of_eq ?_) (le_add_of_nonneg_right hη.le)
    have hj := Z.b_pos_real j
    field_simp
    <;> ring
  filter_upwards [hT q hq,eventually_gt_atTop 0] with n ha hn
  obtain ⟨Y,fi,ne,G,L,W,sign,hb,hg,hm',hp⟩ := ha hn
  letI := fi
  letI := ne
  have hr : Exchange.Reduced S (P.extended_trial T e n) (κ/n) (P.opening_weight T n)
      (P.closing_weight T α (κ/(1+q)) n) :=
    fun _ z => P.place_reduced T α (by positivity) hn z
  obtain ⟨E⟩ := Exchange.sample (T := P.extended_trial T e n) (P.receivers U f e n)
    (div_pos hk (Nat.cast_pos.mpr hn)) hq (a := fun σ => P.pin_weight T κ (ρ σ) n)
    (h := up (height 1 T)) (fun _ => rfl) hr hb hg (fun σ => (hc σ).2 n hn) hm'
  exact ⟨{ E with height := E.height.trans hp }⟩

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBPins

section FileGBAttach
/-!
# 折扣列与原列共用同一张 Hermite 表

只对实际层的变量使用大分数，额外变量可以有任意非负分数。
把每个嵌入的分母收入并入该列的返还，再按同一个嵌入取平均。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Filter Finset
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} (S : Gauss.PriceSystem e)
  (P : Mux K A J D N) (n : ℕ)

variable (w : P.Pins n → ℝ) (L : ℝ)

set_option maxHeartbeats 730000 in
theorem pinWire_size (hL : 0 ≤ L) (hw : ∀ i : Axis D N, L ≤ w (.inl ⟨i.1,some i.2⟩)) (p : Part D N F) :
    size S w L (P.pinWire F n p) ≤ 1 ∧ size S w L (P.pinWire F n (tailPoly p)) ≤ exp (-L) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show tailPoly (MvPolynomial.C a : Part D N F) = 0 by simp [tailPoly],
      map_zero,pinWire,MvPolynomial.eval₂Hom_C]
    exact ⟨size_C ..,by rw [size,map_zero,map_zero];exact (Real.exp_pos _).le⟩
  | add p q h k =>
    rw [tail_add,map_add,map_add]
    exact ⟨(size_add ..).trans (max_le h.1 k.1),(size_add ..).trans (max_le h.2 k.2)⟩
  | mul_X p a h =>
    rw [tail_mul_X,map_mul,show P.pinWire F n (MvPolynomial.X a) = edge (.inl ⟨a.1,some a.2⟩) by
      rw [pinWire,MvPolynomial.eval₂Hom_X'],size_mul,size_edge]
    have hu := (mul_le_mul_of_nonneg_right h.1 (Real.exp_pos (-(w (.inl ⟨a.1,some a.2⟩)))).le).trans_eq
      (one_mul _)
    have ht := hu.trans (Real.exp_le_exp.mpr (neg_le_neg (hw a)))
    exact ⟨ht.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)),ht⟩

def pinAdjust (p : Part D N F) : Poly (P.Pins n) F :=
  knob (P.Pins n) F * P.pinWire F n (tailPoly p)

theorem pinAdjust_close (p : Part D N F) : close (P.pinAdjust n p) = 0 := by
  rw [pinAdjust,map_mul,close_knob,zero_mul]

theorem pinAdjust_size (hL : 0 ≤ L) (hw : ∀ i : Axis D N, L ≤ w (.inl ⟨i.1,some i.2⟩)) (p : Part D N F) :
    size S w L (P.pinAdjust n p) ≤ 1 :=
  perturb_small S w L hL (P.pinWire_size S n w L hL hw p).2

namespace Panel
variable (B : Panel D N F) (U : Bank D N F) (ι f : K →+* F)

def screen : Table D (P.Pins n) (P.Assign n) F where
  y i := blend (P.pinZero n) (U.pinlet P ι f n) i (B.c i) (P.pinWire F n (tailPoly (B.h i)))
  Z i j := P.pinAdjust n (B.z i j)
  φ := 1 + P.pinAdjust n B.gain

theorem restore (T : ℝ)
    (h₂ : ∀ i (a : P.Piece i), a = P.core i) (i : D) (x : P.Assign n) :
    close ((B.screen P n U ι f).y i x) = P.entrySignal ι n T i x := by
  rw [← U.pins_specialize P ι f n T h₂,U.pinned_eq,screen,blend_close,carriers,map_mul,close_edge]

set_option maxHeartbeats 800000 in
theorem screen_original (T : ℝ)
    (h₂ : ∀ i (a : P.Piece i), a = P.core i) (x : P.Assign n)
    (k : ∀ i, (P.extended_trial T ι n).idx i) :
    close ((B.screen P n U ι f).entry n x k) = (P.extended_trial T ι n).gears.coeff x k := by
  have hz (i j) : close ((B.screen P n U ι f).Z i j) = 0 := P.pinAdjust_close n _
  have hp : close (B.screen P n U ι f).φ = 1 := by
    change close (1 + P.pinAdjust n B.gain) = 1
    rw [map_add,map_one,pinAdjust_close,add_zero]
  let r : D → Fin (Nat.card (P.Assign n)) := k
  refine (Table.original (B.screen P n U ι f) n r hz hp x).trans ?_
  change _ = ∏ i : D, (PowerPrice.mark MvPolynomial.X i (r i) :
    MvPolynomial (P.Pins n) F) * P.entrySignal ι n T i x ^ (r i).val
  exact prod_congr rfl fun i _ => by rw [B.restore P n U ι f T h₂]

end Panel

namespace Panel
variable (B : Panel D N F) (U : Bank D N F) (f : K →+* F)

set_option maxHeartbeats 800000 in
theorem screen_adapted (ht : B.Triangular P) (hL : 0 ≤ L) (hw : ∀ i : Axis D N, L ≤ w (.inl ⟨i.1,some i.2⟩))
    (he : ∀ i j, (P.base j).lo < (P.base i).lo → w (P.pinZero n j) + L ≤ w (P.pinZero n i)) :
    (B.screen P n U e f).Adapted S w L (U.pinned P e f n) := by
  rw [U.pinned_eq]
  refine ⟨fun i => ?_,fun i j => P.pinAdjust_size S n w L hL hw (B.z i j),?_⟩
  · exact blend_mem S w L (P.pinZero n) (U.pinlet P e f n) i (B.c i) _
      hL (P.pinWire_size S n w L hL hw (B.h i)).2 (fun j h => he i j (ht i j h))
  · refine (size_add ..).trans (max_le ?_ (P.pinAdjust_size S n w L hL hw B.gain))
    rw [size,map_one,map_one]

theorem generated (ht : B.Triangular P) (hL : 0 ≤ L) (hw : ∀ i : Axis D N, L ≤ w (.inl ⟨i.1,some i.2⟩))
    (he : ∀ i j, (P.base j).lo < (P.base i).lo → w (P.pinZero n j) + L ≤ w (P.pinZero n i))
    (hm : ∀ i a, w (.inr (i,a)) = 0) (k : D → Fin (Nat.card (P.Assign n))) :
    (fun x => (B.screen P n U e f).entry n x k) ∈
      envelope S.arena S.cold (put w (-L)) (U.pinned P e f n) :=
  Table.entry_mem _ _ _ _ _ _ _ hm (B.screen_adapted S P n w L U f ht hL hw he)

end Panel
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Filter Finset Topology
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} (S : Gauss.PriceSystem e)
  (P : Mux K A J D N) (U : (K →+* ℂ) → Bank D N F)
  (B : (K →+* ℂ) → Panel D N F) (f : (K →+* ℂ) → K →+* F)
  (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (M : (K →+* ℂ) → ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ)
  (c : ℝ)

def PinMeasured (e : K →+* F) (b : ℝ) : Prop :=
  letI useAssign (a : ℝ) : Fintype (P.Assign a) := Fintype.ofFinite _
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ W R : (K →+* ℂ) → ℝ, (𝔼 σ, R σ) ≤ b + δ ∧
      ∀ σ, ∀ τ : F →+* ℂ, τ.comp e = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
      ∀ w : P.Pins n → ℂ, (∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (P.ratesAt (ρ σ) i j)) →
        ((B σ).screen P n (U σ) e (f σ)).Comparison τ (put w z)
          (exp (-2*c)) (W σ) (R σ)

variable {T q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n)

def showcase (e : K →+* F) (n : ℕ) (σ : K →+* ℂ) :=
  ((B σ).screen P n (U σ) e (f σ)).entry n

def pinSign (n : ℕ) : Unit → P.Pins n → Bool := fun _ _ => false

section
variable [Fintype (P.Assign n)] (W R : (K →+* ℂ) → ℝ)

set_option maxHeartbeats 1200000 in
theorem bound_showcase
    (ha : ∀ σ, ∀ τ : F →+* ℂ, τ.comp e = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
      ∀ w : P.Pins n → ℂ, (∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (P.ratesAt (ρ σ) i j)) →
        ((B σ).screen P n (U σ) e (f σ)).Comparison τ (put w z)
          (exp (-2*c)) (W σ) (R σ)) :
    (P.extended_trial T e n).Bounds e (P.pin_params V hk hq T ρ (P.penalties c) hn)
      (P.showcase U B f e n) M (fun σ => n*R σ+P.margin n) (fun σ => n*W σ)
      (P.pinSign n) := by
  intro σ τ hτ z hz w hw
  have hr := P.uniform_pins V hk hq T ρ hn σ c
  rw [show (P.pin_params V hk hq T ρ (P.penalties c) hn).radius σ = _ from hr] at hw
  have hu := ha σ τ hτ z hz w (fun i j => hw (.inl ⟨i,j⟩))
  obtain ⟨b,hb,hu',hv⟩ := Table.comparison_bound τ
    (fun i k => hw (.inr (i,k))) hu (Real.exp_pos _) hn
  refine ⟨fun _ => b,fun _ => hb,?_,?_⟩
  · intro j x k
    have h : signed (P.pinSign n j) w = w := by
      funext a
      simp [signed,pinSign]
    rw [h]
    exact hu' x k
  rw [Fintype.expect_const]
  exact hv

end

set_option maxHeartbeats 950000 in
theorem all_pinned (hm : ∀ σ, 0 ≤ κ*M σ) (ht : ∀ σ, (B σ).Triangular P) :
    ∀ᶠ T in atTop, ∀ n : ℕ, 0 < n → ∀ σ k,
      (fun x => P.showcase U B f e n σ x k) ∈ envelope S.arena S.cold
        (P.pinWeights T κ M ρ n σ) (P.receivers U f e n σ) := by
  filter_upwards [P.early_enough (κ := κ) M ρ,P.edge_order (κ := κ) ρ M] with T h₁ h₂
  intro n hn σ k
  have hL : 0 ≤ κ/n * M σ := by
    rw [div_mul_eq_mul_div]
    exact div_nonneg (hm σ) (Nat.cast_nonneg _)
  exact (B σ).generated S P n (P.pin_weight T κ (ρ σ) n) (κ/n*M σ) (U σ) (f σ)
    (ht σ) hL (h₁ σ n hn) (fun i j h => h₂ σ i j h n hn) (fun _ _ => rfl) k

set_option maxHeartbeats 1500000 in
theorem package_pins (hm : ∀ σ, 0 ≤ κ*M σ) (ht : ∀ σ, (B σ).Triangular P)
    (ha : ∀ i (a : P.Piece i), a = P.core i)
    {b : ℝ} (hc : P.PinMeasured U B f M ρ c e b) :
    P.pinMatrices V U f hk M ρ (P.penalties c) b S := by
  letI useAssign (a : ℝ) : Fintype (P.Assign a) := Fintype.ofFinite _
  intro δ hδ
  filter_upwards [P.all_pinned S U B f M ρ hm ht] with T he
  intro q hq
  filter_upwards [hc (δ/2) (half_pos hδ),P.margin_small (half_pos hδ)] with n h hδ'
  intro hn
  obtain ⟨W,R,hR,ha'⟩ := h
  refine ⟨Unit,inferInstance,inferInstance,P.showcase U B f e n,
    fun σ => n*R σ+P.margin n,fun σ => n*W σ,P.pinSign n,
    P.bound_showcase (T := T) U B f V hk M ρ c hq hn W R ha',
    fun σ => (B σ).screen_original P n (U σ) e (f σ) T ha,he n hn,?_⟩
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  linarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n),hδ']

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice WindowPrice.Mux Cone Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (Z : Realization K) (P : Mux K A J D N) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (c : ℝ) (b : ℝ)

def pin_arch : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (U : (K →+* ℂ) → Bank D N (AlgebraicClosure K))
      (B : (K →+* ℂ) → Panel D N (AlgebraicClosure K))
      (f : (K →+* ℂ) → K →+* AlgebraicClosure K)
      (M : (K →+* ℂ) → ℝ), (∀ σ, 0 ≤ M σ) ∧ (∀ σ, (B σ).Triangular P) ∧
        P.PinMeasured U B f M ρ c (algebraMap K (AlgebraicClosure K)) (b+ε)

set_option maxHeartbeats 1600000 in
theorem pin_joint (hs : ∀ i k, P.start i = P.start k)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hv : P.Covered V) (h : pin_arch P ρ c b) :
    Cascade.net Z.Z Z.v₀ hk V P (P.discount κ) ≤
      κ*(b + P.fine_budget (P.penalties c) -
        (𝔼 σ, (P.rebate (ρ σ) + P.dueAt 1 σ))) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨L,_⟩ := P.setup Z.v₀ hs hw (le_refl (0:ℝ))
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨U,B,f,M,hm,ht,hc⟩ := h (ε/κ) (div_pos he hk)
  have hm' (σ) := mul_nonneg hk.le (hm σ)
  have ha := P.package_pins Z.S U B f V hk M ρ c hm' ht L.single hc
  have hr := P.attain_pins Z.Z V U f hk M ρ (P.penalties c) (b + ε/κ) Z.v₀
    Z.valid hs hw hm' ha
  have hσ : (fun σ => Cascade.raiseBy P Z.Z Z.v₀ (P.discount κ) - κ*P.rebate (ρ σ)) =
      (fun σ => Cascade.raiseBy P Z.Z Z.v₀ (P.discount κ) + P.dueAt κ σ -
        κ*(P.rebate (ρ σ) + P.dueAt 1 σ)) := by
    funext σ
    have hh : P.dueAt κ σ = κ * P.dueAt 1 σ := by
      rw [dueAt,dueAt,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh]
    ring
  rw [hσ] at hr
  have hu := Cascade.balanced P Z.Z Z.v₀ hk V Z.valid Z.core hv
    (c := fun σ => P.rebate (ρ σ) + P.dueAt 1 σ) (P.discount κ) hr
  have he' : κ*(ε/κ) = ε := mul_div_cancel₀ _ hk.ne'
  linarith only [hu,he']

end Goldbach.Arithmetic.Glass.Realization
end

/-!
# 共用页面上的两组列

投影只删去辅助噪声，不动页面字母。所有混合矩阵系数只在第一组中使用。
第二组可以和第一组同扇区、同频率，仍然只有本列的直接项。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.Transcendence.Arith
open Finset
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (Q : Mux K A J (D ⊕ E) N)

def mainPart : Mux K A J D N where
  off := Q.off
  off_pos := Q.off_pos
  tap := Q.tap
  win i := Q.win (.inl i)
  base i := Q.base (.inl i)
  start i := Q.start (.inl i)
  start_gt i := Q.start_gt (.inl i)
  page i := Q.page (.inl i)
  page_off i := Q.page_off (.inl i)
  top i := Q.top (.inl i)

def auxPart : Mux K A J E N where
  off := Q.off
  off_pos := Q.off_pos
  tap := Q.tap
  win i := Q.win (.inr i)
  base i := Q.base (.inr i)
  start i := Q.start (.inr i)
  start_gt i := Q.start_gt (.inr i)
  page i := Q.page (.inr i)
  page_off i := Q.page_off (.inr i)
  top i := Q.top (.inr i)

def trim {b : ℝ} (x : Q.Assign b) : Q.mainPart.Assign b :=
  (x.1,fun a => x.2 ⟨.inl a.1,a.2⟩)

def splitAssign (b : ℝ) : Q.Assign b ≃ Q.mainPart.Assign b × (Q.auxPart.Noise → Seed b) where
  toFun x := (Q.trim x,fun a => x.2 ⟨.inr a.1,a.2⟩)
  invFun x := (x.1.1,fun
    | ⟨.inl i,t⟩ => x.1.2 ⟨i,t⟩
    | ⟨.inr i,t⟩ => x.2 ⟨i,t⟩)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext a
    rcases a with ⟨i|i,t⟩ <;> rfl
  right_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_ <;> funext a <;> cases a <;> rfl

theorem trim_mean [Finite D] [Finite E] {b : ℝ} [Fintype (Q.Assign b)]
    [Fintype (Q.mainPart.Assign b)] (f : Q.mainPart.Assign b → ℝ) :
    (𝔼 x : Q.Assign b, f (Q.trim x)) = 𝔼 x : Q.mainPart.Assign b, f x := by
  letI := Fintype.ofFinite (Q.auxPart.Noise → Seed b)
  refine (Fintype.expect_equiv (Q.splitAssign b) _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp

variable {F : Type} [Field F]

def firstAxis (E : Type) (a : Axis D N) : Axis (D ⊕ E) N := ⟨.inl a.1,a.2⟩

def upPoly (E : Type) (p : Part D N F) : Part (D ⊕ E) N F :=
  MvPolynomial.rename (firstAxis E) p

def Bank.attach (U : Bank D N F) (E : Type) : Bank (D ⊕ E) N F where
  single j
    | .inl i, .inl k, .inl a => upPoly E (U.single j i k a)
    | _,_,_ => 0
  double j
    | .inl i, .inl k, .inl a, .inl b => upPoly E (U.double j i k a b)
    | _,_,_,_ => 0
  direct j
    | .inl i, .inl k, .inl a => upPoly E (U.direct j i k a)
    | _,_,_ => 0
  dual j
    | .inl i, .inl k, .inl a => upPoly E (U.dual j i k a)
    | _,_,_ => 0

def Panel.attach (B : Panel D N F) (E : Type) : Panel (D ⊕ E) N F where
  c
    | .inl i, .inl k => B.c i k
    | _,_ => 0
  h
    | .inl i => upPoly E (B.h i)
    | .inr _ => 0
  z
    | .inl i, .inl k => upPoly E (B.z i k)
    | _,_ => 0
  gain := upPoly E B.gain

theorem Panel.attach_triangular {B : Panel D N F} (h : B.Triangular Q.mainPart) :
    (B.attach E).Triangular Q := by
  rintro (i|i) (j|j) he
  · exact h i j he
  all_goals exact (he rfl).elim

theorem near_left (j : Fin N) (i k : D) :
    Q.nearSide j (.inl i) (.inl k) ↔ Q.mainPart.nearSide j i k := by
  simp only [nearSide,Sum.inl.injEq]
  rfl

theorem connected_left (j : Fin N) (i k : D) :
    Q.connected j (.inl i) (.inl k) ↔ Q.mainPart.connected j i k := by
  simp only [connected,Sum.inl.injEq]
  rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
open Cone Sensor Gauss OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  {F B : Type} [Field F] [CommRing B] [Fintype D] [Fintype E]
  (Q : Mux K A J (D ⊕ E) N) (U : Bank D N F)
  (g : Part (D ⊕ E) N F →+* B) (u : B)

def restrict (g : Part (D ⊕ E) N F →+* B) : Part D N F →+* B :=
  g.comp (MvPolynomial.rename (firstAxis E)).toRingHom

theorem restrict_eval (E : Type) (τ : F →+* B) (w : Axis (D ⊕ E) N → B) :
    restrict (MvPolynomial.eval₂Hom τ w) = MvPolynomial.eval₂Hom τ (w ∘ firstAxis E) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only [restrict,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      MvPolynomial.rename_C,MvPolynomial.eval₂Hom_C]
  · intro i
    change MvPolynomial.eval₂Hom τ w (MvPolynomial.rename _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
    rfl

theorem restrict_var (i : D) (j : Fin (N+1)) :
    restrict g (V i j) = g (V (.inl i) j) := by
  change g (MvPolynomial.rename _ (MvPolynomial.X _)) = _
  rw [MvPolynomial.rename_X]
  rfl

theorem restrict_apply (p : Part D N F) :
    restrict g p = g (upPoly E p) := rfl

private theorem rename_when (p : Prop) [Decidable p] (x : Part D N F) :
    MvPolynomial.rename (firstAxis E) (if p then x else 0) =
      if p then MvPolynomial.rename (firstAxis E) x else 0 := by
  by_cases h : p <;> simp [h]

theorem left_linear (j : Fin N) (i k : D) :
    (U.attach E).linear Q j (.inl i) (.inl k) = upPoly E (U.linear Q.mainPart j i k) := by
  have hf (x : D) : Q.freq (j.val+1) (.inl x) = Q.mainPart.freq (j.val+1) x := rfl
  simp [linear,Fintype.sum_sum_type,attach,upPoly,Q.near_left,V,firstAxis,rename_when,hf]

set_option maxHeartbeats 800000 in
theorem left_higher (j : Fin N) (i k : D) :
    (U.attach E).higher Q j (.inl i) (.inl k) = upPoly E (U.higher Q.mainPart j i k) := by
  simp [higher,Fintype.sum_sum_type,attach,upPoly,Q.near_left,V,firstAxis,rename_when]

theorem left_start (j : Fin N) (i k : D) :
    start (F := F) j (Sum.inl (β := E) i) (.inl k) = upPoly E (start j i k) := by
  by_cases h : i = k <;> simp [start,upPoly,V,firstAxis,h]

theorem left_via (j : Fin N) (i k : D) :
    (U.attach E).via Q g u j (.inl i) (.inl k) = U.via Q.mainPart (restrict g) u j i k := by
  simp only [via,Q.connected_left,left_start,left_higher,left_linear,restrict_apply]

theorem other_via (j : Fin N) (i : D) (k : E) :
    (U.attach E).via Q g u j (.inl i) (.inr k) = 0 := by
  simp [via,start,linear,higher,attach]

set_option maxHeartbeats 900000 in
theorem right_via (j : Fin N) (i : E) (k : D ⊕ E) :
    (U.attach E).via Q g u j (.inr i) k = if .inr i = k then g (V (.inr i) j.succ) else 0 := by
  by_cases h : Sum.inr (α := D) i = k
  · subst k
    simp [via,start,linear,higher,attach,Q.self_connected]
  simp [via,start,linear,higher,attach,h]

theorem left_revise (j : Fin N) (i : D) (x y : D ⊕ E → B) :
    (U.attach E).revise Q g u j (.inl i) x y =
      U.revise Q.mainPart (restrict g) u j i (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  rw [revise,revise,Fintype.sum_sum_type]
  refine congrArg (fun r : B => u*r) ?_
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine sum_congr rfl fun k _ => ?_
    refine congrArg (fun r : B => if (Q.win (.inl k)).cut = (Q.win (.inl i)).cut then r else 0) ?_
    rw [Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    · refine sum_congr rfl fun a _ => ?_
      rw [restrict_var]
      rfl
    · refine sum_eq_zero fun a _ => ?_
      simp [attach]
  · refine sum_eq_zero fun k _ => ?_
    split
    · refine sum_eq_zero fun a _ => ?_
      simp [attach]
    · rfl

theorem right_revise (j : Fin N) (i : E) (x y : D ⊕ E → B) :
    (U.attach E).revise Q g u j (.inr i) x y = 0 := by
  simp [revise,attach]

variable (x : Fin (N+1) → D ⊕ E → B) (y : Fin N → D ⊕ E → B)

theorem left_stream (j : Fin (N+1)) (i : D) :
    (U.attach E).stream Q g u x y j (.inl i) =
      U.stream Q.mainPart (restrict g) u (fun k => x k ∘ Sum.inl)
        (fun k => y k ∘ Sum.inl) j i := by
  revert i
  induction j using Fin.reverseInduction with
  | last => intro i; rw [end_stream,end_stream]; rfl
  | cast j ih =>
    intro i
    rw [step_stream,step_stream,jump,jump,left_revise,Fintype.sum_sum_type]
    simp only [left_via,other_via,zero_mul,sum_const_zero,add_zero,ih,Function.comp_apply]

theorem right_stream (j : Fin N) (i : E) :
    (U.attach E).stream Q g u x y j.castSucc (.inr i) =
      x j.castSucc (.inr i) + g (V (.inr i) j.succ) *
      (U.attach E).stream Q g u x y j.succ (.inr i) := by
  rw [step_stream,jump,right_revise,add_zero]
  simp [right_via,ite_mul]

end OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.Transcendence.Arith
open Finset
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [Fintype E] [Finite X] [Nonempty X] [Fintype J]
  (Q : Mux K A J (D ⊕ E) N)

def Ordinary : Prop := ∀ i : D, (Q.win (.inl i)).tau = 0 ∧ (Q.win (.inl i)).d = 1

variable (n : ℕ) (τ : F →+* ℂ) (w : Q.Pins n → ℂ) (s : ℂ)

def mainPoint : Q.mainPart.Nodes n → ℂ
  | .inl ⟨i,j⟩ => w (.inl ⟨.inl i,some j⟩)
  | .inr _ => 0

def readFull := MvPolynomial.eval₂Hom τ (put w s)
def readMain := MvPolynomial.eval₂Hom τ (put (Q.mainPoint n w) s)

theorem read_extra (i : D ⊕ E) :
    Q.readFull n τ w s (Q.extraPin n i) =
      if (Q.win i).tau = 0 then 1 else w (.inl ⟨i,none⟩) := by
  rw [extraPin,readFull]
  split
  · exact map_one _
  rw [edge,MvPolynomial.eval₂Hom_X']
  rfl

theorem read_edge (i : D ⊕ E) :
    Q.readFull n τ w s (edge (Q.pinZero n i)) = w (.inl ⟨i,some 0⟩) := by
  rw [readFull,edge,MvPolynomial.eval₂Hom_X']
  rfl

theorem read_same (i : D) :
    Q.readFull n τ w s (edge (Q.pinZero n (.inl i))) =
      Q.readMain n τ w s (edge (Q.mainPart.portZero n i)) := by
  rw [Q.read_edge,readMain,edge,MvPolynomial.eval₂Hom_X']
  rfl

theorem read_constant (a : F) :
    Q.readFull n τ w s (MvPolynomial.C a) = Q.readMain n τ w s (MvPolynomial.C a) := by
  rw [readFull,readMain,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]

theorem read_knob :
    Q.readFull n τ w s (knob (Q.Pins n) F) =
      Q.readMain n τ w s (knob (Q.mainPart.Nodes n) F) := by
  rw [readFull,readMain,knob,knob,map_sub,map_one,map_sub,map_one,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  rfl

theorem projection :
    Bank.restrict ((Q.readFull n τ w s).comp (Q.pinWire F n)) =
      (Q.readMain n τ w s).comp (Q.mainPart.wire F n) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [Bank.restrict_apply,upPoly,MvPolynomial.rename_C,RingHom.comp_apply,
      RingHom.comp_apply,wire,pinWire,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,
      Q.read_constant]
  intro a
  rw [Bank.restrict_apply,upPoly,MvPolynomial.rename_X,RingHom.comp_apply,
    RingHom.comp_apply,wire,pinWire,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',
    readFull,readMain,edge,edge,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  rfl

theorem read_tail (p : Part D N F) :
    Q.readFull n τ w s (Q.pinWire F n (tailPoly (upPoly E p))) =
      Q.readMain n τ w s (Q.mainPart.wire F n (tailPoly p)) := by
  have ht : tailPoly (upPoly E p) = upPoly E (tailPoly p) := by
    simp [upPoly,tailPoly]
  rw [ht]
  exact DFunLike.congr_fun (Q.projection n τ w s) (tailPoly p)

theorem read_adjust (p : Part D N F) :
    Q.readFull n τ w s (Q.pinAdjust n (upPoly E p)) =
      Q.readMain n τ w s (Q.mainPart.adjust n p) := by
  rw [pinAdjust,adjust,map_mul,map_mul,Q.read_knob,Q.read_tail]

variable (U : Bank D N F) (B : Panel D N F) (e f : K →+* F)
  (ho : Q.Ordinary) (x : Q.Assign n)

include ho in
set_option maxHeartbeats 1250000 in
theorem read_left (i : D) :
    Q.readFull n τ w s ((U.attach E).pinlet Q e f n (.inl i) x) =
      Q.readMain n τ w s (U.inlet Q.mainPart e f n i (Q.trim x)) := by
  have h₁ : (Q.readFull n τ w s).comp MvPolynomial.C = τ :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  have h₂ : (Q.readMain n τ w s).comp MvPolynomial.C = τ :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  have ht : (fun j => Q.mixedSource e τ (Q.readFull n τ w s ∘ Q.extraPin n) x j ∘ Sum.inl) =
      (fun j => τ ∘ Q.mainPart.source e (Q.trim x) j) := by
    funext j k
    simp only [Function.comp_apply,mixedSource,Q.read_extra,(ho k).1,ite_true,(ho k).2,
      map_one,one_mul,source,map_add]
    <;> rfl
  rw [Bank.pinlet,Bank.branch,Bank.map_chord,Bank.chord,h₁,Bank.left_stream,
    Q.projection,ht,Q.read_knob,Bank.inlet,Bank.inner,Bank.map_pulse,h₂,Bank.pulse]
  rfl

def enlarged :=
  (B.attach E).screen Q n (U.attach E) e f

theorem read_phase :
    Q.readFull n τ w s (Q.enlarged n U B e f).φ =
      Q.readMain n τ w s (B.board Q.mainPart n U e f).φ := by
  change Q.readFull n τ w s (1 + Q.pinAdjust n (upPoly E B.gain)) =
    Q.readMain n τ w s (1 + Q.mainPart.adjust n B.gain)
  rw [map_add,map_one,map_add,map_one,Q.read_adjust]

theorem read_hessian (i k : D) :
    Q.readFull n τ w s ((Q.enlarged n U B e f).Z (.inl i) (.inl k)) =
      Q.readMain n τ w s ((B.board Q.mainPart n U e f).Z i k) :=
  Q.read_adjust n τ w s _

theorem hessian_right (i : D ⊕ E) (k : E) :
    (Q.enlarged n U B e f).Z i (.inr k) = 0 := by
  cases i <;> simp [enlarged,Panel.screen,Panel.attach,pinAdjust,tailPoly]

theorem hessian_lower (i : E) (k : D ⊕ E) :
    (Q.enlarged n U B e f).Z (.inr i) k = 0 := by
  cases k <;> simp [enlarged,Panel.screen,Panel.attach,pinAdjust,tailPoly]

include ho in
set_option maxHeartbeats 1600000 in
theorem read_signal (i : D) :
    Q.readFull n τ w s ((Q.enlarged n U B e f).y (.inl i) x) =
      Q.readMain n τ w s ((B.board Q.mainPart n U e f).y i (Q.trim x)) := by
  simp only [enlarged,Panel.screen,Panel.board,blend,carriers,Fintype.sum_sum_type,
    Panel.attach,map_add,map_sum,map_mul,MvPolynomial.C_0,map_zero,mul_zero,zero_mul,
    sum_const_zero,add_zero,Q.read_same,Q.read_left n τ w s U e f ho x,Q.read_constant,
    Q.read_knob,Q.read_tail]

theorem aux_signal (i : E) :
    (Q.enlarged n U B e f).y (.inr i) x =
      edge (Q.pinZero n (.inr i)) * (U.attach E).pinlet Q e f n (.inr i) x := by
  simp [enlarged,Panel.screen,Panel.attach,blend,carriers,tailPoly]

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBAttach

section FileGBAuxFee
/-!
# 辅助列的逐页界

先固定所有页的字母。主列的数值保持不变。其余列只传同一列，
第二层开始每次乘以模长二分之一的数。首层按分母和信号的共同上界缩放。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.Transcendence.Arith
open Real (exp log)
open Finset
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (Q : Mux K A J (D ⊕ E) N)

structure Envelope (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  signal : ∀ (σ : K →+* ℂ) (i : E) (x : X),
    exp (Q.win (.inr i)).tau * ‖σ ((Q.win (.inr i)).x x)‖ ≤ C * ‖σ (Q.win (.inr i)).d‖

def auxHead (C c : ℝ) (σ : K →+* ℂ) (i : E) :=
  PowerPrice.alpha c (Q.weight (.inr i)) - log (C+1) - log ‖σ (Q.win (.inr i)).d‖

def augmented (C c : ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (σ : K →+* ℂ) :
    D ⊕ E → Fin (N+1) → ℝ :=
  Sum.elim (ρ σ) (fun i => Fin.cases (Q.auxHead C c σ i) (fun _ => -log 2))

theorem aux_nonzero (σ : K →+* ℂ) (i : E) : 0 < ‖σ (Q.win (.inr i)).d‖ :=
  norm_pos_iff.mpr ((map_ne_zero σ).mpr fun he =>
    (Q.win (.inr i)).ne (NumberField.RingOfIntegers.ext he))

theorem aux_first {C : ℝ} (hC : 0 ≤ C) (c : ℝ) (σ : K →+* ℂ) (i : E) :
    exp (Q.auxHead C c σ i) * (2*((C+1)*‖σ (Q.win (.inr i)).d‖)) =
      2*exp (PowerPrice.alpha c (Q.weight (.inr i))) := by
  have h := Q.aux_nonzero σ i
  have hp : 0 < C+1 := by positivity
  rw [auxHead,Real.exp_sub,Real.exp_sub,Real.exp_log h,Real.exp_log hp]
  field_simp

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [Fintype E] [Finite X] [Nonempty X] [Fintype J]
  (n : ℕ) (τ : F →+* ℂ) (w : Q.Pins n → ℂ) (s : ℂ)
  (U : Bank D N F) (B : Panel D N F) (e f : K →+* F)

def auxiliaryInput (x : Q.Assign n) (j : Fin (N+1)) (i : E) :=
  Q.mixedSource e τ (Q.readFull n τ w s ∘ Q.extraPin n) x j (.inr i)

def auxiliarySignal (x : Q.Assign n) (j : Fin (N+1)) (i : E) :=
  Q.readFull n τ w s ((U.attach E).branch Q e f n x j (.inr i))

theorem aux_tail (x : Q.Assign n) (i : E) :
    Q.auxiliarySignal n τ w s U e f x (Fin.last N) i =
      Q.auxiliaryInput n τ w s e x (Fin.last N) i := by
  have hc : (Q.readFull n τ w s).comp MvPolynomial.C = τ :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  rw [auxiliarySignal,Bank.branch,Bank.map_chord,Bank.chord,hc,Bank.end_stream]
  rfl

set_option maxHeartbeats 1200000 in
theorem aux_step (x : Q.Assign n) (j : Fin N) (i : E) :
    Q.auxiliarySignal n τ w s U e f x j.castSucc i =
      Q.auxiliaryInput n τ w s e x j.castSucc i + w (.inl ⟨.inr i,some j.succ⟩) *
        Q.auxiliarySignal n τ w s U e f x j.succ i := by
  have hc : (Q.readFull n τ w s).comp MvPolynomial.C = τ :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  have hv : ((Q.readFull n τ w s).comp (Q.pinWire F n))
      (Bank.V (.inr i) j.succ) = w (.inl ⟨.inr i,some j.succ⟩) := by
    rw [RingHom.comp_apply,pinWire_var,readFull,edge,MvPolynomial.eval₂Hom_X']
    rfl
  simp only [auxiliarySignal,Bank.branch,Bank.map_chord,hc]
  simp only [Bank.chord]
  rw [Bank.right_stream,hv]
  rfl

variable {C c : ℝ} {ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ} {σ : K →+* ℂ}
  (hC : Q.Envelope C) (hτ : τ.comp e = σ)
  (hw : ∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (Q.ratesAt (Q.augmented C c ρ σ) i j))

include hw in
theorem aux_scalar (i : E) : ‖Q.readFull n τ w s (Q.extraPin n (.inr i))‖ =
    exp (Q.win (.inr i)).tau := by
  rw [Q.read_extra]
  split
  next h => rw [h,norm_one,Real.exp_zero]
  exact hw _ none

include hw hC hτ in
set_option maxHeartbeats 1200000 in
theorem aux_input_bound (x : Q.Assign n) (j : Fin (N+1)) (i : E) :
    ‖Q.auxiliaryInput n τ w s e x j i‖ ≤ (C+1)*‖σ (Q.win (.inr i)).d‖ := by
  have hx : exp (Q.win (.inr i)).tau * ‖σ (Q.carrier true (.inr i) j x.1)‖ ≤
      C*‖σ (Q.win (.inr i)).d‖ := by
    cases j using Fin.lastCases with
    | last =>
      have hz : (Q.carrier true (.inr i) (Fin.last N) x.1 : K) = 0 := by simp [carrier]
      rw [hz,map_zero,norm_zero,mul_zero]
      exact mul_nonneg hC.nonneg (norm_nonneg _)
    | cast j =>
      simp only [carrier,ite_true,Fin.lastCases_castSucc]
      exact hC.signal σ i _
  have he (z : K) : τ (e z) = σ z := DFunLike.congr_fun hτ z
  unfold auxiliaryInput mixedSource
  refine (norm_add_le ..).trans ?_
  rw [Function.comp_apply,norm_mul,norm_mul,Q.aux_scalar n τ w s hw,he,he,
    Seed.norm_embedding_value,mul_one,add_mul,one_mul]
  exact add_le_add hx le_rfl

include hw hC hτ in
theorem aux_signal_bound (x : Q.Assign n) (j : Fin (N+1)) (i : E) :
    ‖Q.auxiliarySignal n τ w s U e f x j i‖ ≤ 2*((C+1)*‖σ (Q.win (.inr i)).d‖) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [Q.aux_tail]
    have hx := Q.aux_input_bound n τ w s e hC hτ hw x (Fin.last N) i
    linarith only [hx,norm_nonneg (Q.auxiliaryInput n τ w s e x (Fin.last N) i)]
  | cast j ih =>
    rw [Q.aux_step]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,hw]
    have hd : Q.ratesAt (Q.augmented C c ρ σ) (.inr i) (some j.succ) = -log 2 := by
      simp [ratesAt,augmented]
    rw [hd,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith only [Q.aux_input_bound n τ w s e hC hτ hw x j.castSucc i,ih]

include hw hC hτ in
theorem aux_value (x : Q.Assign n) (i : E) :
    ‖Q.readFull n τ w s ((Q.enlarged n U B e f).y (.inr i) x)‖ ≤
      2*exp (PowerPrice.alpha c (Q.weight (.inr i))) := by
  rw [Q.aux_signal,map_mul,Q.read_edge,norm_mul,hw]
  have hd : Q.ratesAt (Q.augmented C c ρ σ) (.inr i) (some 0) = Q.auxHead C c σ i := by
    simp [ratesAt,augmented]
  rw [hd,← Q.aux_first hC.nonneg c σ i]
  exact mul_le_mul_of_nonneg_left (Q.aux_signal_bound n τ w s U e f hC hτ hw x 0 i)
    (Real.exp_pos _).le

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open Finset
open Real (exp)
open scoped Classical BigOperators

theorem linear_price {c p : ℝ} (hp : 0 < p) {y : ℂ}
    (hy : ‖y‖ ≤ 2*exp (PowerPrice.alpha c p)) (w : ℂ) :
    (y*w).re ≤ 2*p + ‖w‖^2/(2*exp (-2*c)) := by
  let r := exp (-2*c)
  have hr : 0 < r := Real.exp_pos _
  have hb : r * (2*exp (PowerPrice.alpha c p))^2 / 2 = 2*p := by
    rw [show r = p * exp (-2*PowerPrice.alpha c p) from (PowerPrice.param hp c).symm]
    rw [mul_pow, sq (exp _),← Real.exp_add,← two_mul]
    rw [neg_mul,Real.exp_neg]
    field_simp
    <;> ring
  have ha : r * ‖y‖^2 / 2 ≤ 2*p :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hy 2) hr.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq hb
  calc
    _ ≤ ‖y‖*‖w‖ := (Complex.re_le_norm _).trans_eq (norm_mul ..)
    _ ≤ r*‖y‖^2/2 + ‖w‖^2/(2*r) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*r)]
      nlinarith only [sq_nonneg (r*‖y‖-‖w‖)]
    _ ≤ _ := add_le_add ha le_rfl

theorem Dominates.adjoin {D E : Type} [Fintype D] [Fintype E]
    {c a : ℝ} {y : D → ℂ} {Z : D → D → ℂ} (h : Dominates (exp (-2*c)) y Z a)
    {u : D ⊕ E → ℂ} {M : D ⊕ E → D ⊕ E → ℂ}
    (hu : ∀ i, u (.inl i) = y i)
    (hl : ∀ i j, M (.inl i) (.inl j) = Z i j)
    (hr : ∀ i j, M i (.inr j) = 0) (hb : ∀ i j, M (.inr i) j = 0)
    (p : E → ℝ) (hp : ∀ i, 0 < p i)
    (hf : ∀ i, ‖u (.inr i)‖ ≤ 2*exp (PowerPrice.alpha c (p i))) :
    Dominates (exp (-2*c)) u M (a + ∑ i, 2*p i) := by
  intro w
  have he : form u M w = form y Z (w ∘ Sum.inl) + ∑ i : E, u (.inr i)*w (.inr i) := by
    simp only [form,Fintype.sum_sum_type,hu,hl,hr,hb,zero_mul,sum_const_zero,add_zero,
      Function.comp_apply]
    ring
  have hd := h (w ∘ Sum.inl)
  have ht := sum_le_sum (s := univ) fun i _ => linear_price (hp i) (hf i) (w (.inr i))
  rw [he,Complex.add_re,Complex.re_sum,Fintype.sum_sum_type]
  rw [sum_add_distrib] at ht
  simp only [Function.comp_apply] at hd
  linarith only [ht,hd]

end OAI.NumberTheory.Beal.Gauss.Hermite
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.Transcendence.Arith
open Real (exp log)
open Finset
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [Fintype E] [Finite X] [Nonempty X] [Fintype J]
  (Q : Mux K A J (D ⊕ E) N)

def auxiliaryCost := ∑ i : E, 2 * Q.weight (.inr i)

theorem aux_nonneg : 0 ≤ Q.auxiliaryCost :=
  sum_nonneg fun i _ => mul_nonneg (by norm_num) (Q.weight_pos _).le

variable (n : ℕ) (τ : F →+* ℂ) (w : Q.Pins n → ℂ) (s : ℂ)
  (U : Bank D N F) (B : Panel D N F) (e f : K →+* F)
  {C c : ℝ} {ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ} {σ : K →+* ℂ}
  (ho : Q.Ordinary) (hC : Q.Envelope C) (hτ : τ.comp e = σ)
  (hw : ∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (Q.ratesAt (Q.augmented C c ρ σ) i j))

include ho hC hτ hw

set_option maxHeartbeats 1800000 in
theorem attach_price (x : Q.Assign n) {a : ℝ}
    (hp : (B.board Q.mainPart n U e f).Priced τ (put (Q.mainPoint n w) s) (exp (-2*c))
      (Q.trim x) a) :
    (Q.enlarged n U B e f).Priced τ (put w s) (exp (-2*c)) x (a+Q.auxiliaryCost) := by
  obtain ⟨H,A,hh,hp,ha⟩ := hp
  refine ⟨H,A+Q.auxiliaryCost,?_,?_,by linarith only [ha]⟩
  · exact (congrArg norm (Q.read_phase n τ w s U B e f)).trans_le hh
  refine hp.adjoin (Q.read_signal n τ w s U B e f ho x)
    (Q.read_hessian n τ w s U B e f) ?_ ?_ (fun i => Q.weight (.inr i))
    (fun i => Q.weight_pos _) (Q.aux_value n τ w s U B e f hC hτ hw x)
  · intro i j
    rw [Q.hessian_right,map_zero]
  intro i j
  rw [Q.hessian_lower,map_zero]

set_option maxHeartbeats 1600000 in
theorem attach_bound [Fintype (Q.Assign n)] [Fintype (Q.mainPart.Assign n)] {W R : ℝ}
    (hp : (B.board Q.mainPart n U e f).Comparison τ (put (Q.mainPoint n w) s) (exp (-2*c)) W R) :
    (Q.enlarged n U B e f).Comparison τ (put w s) (exp (-2*c)) W (R+Q.auxiliaryCost) := by
  obtain ⟨a,ha,hp,ht⟩ := hp
  refine ⟨fun x => a (Q.trim x)+Q.auxiliaryCost,fun x => ?_,fun x =>
    Q.attach_price n τ w s U B e f ho hC hτ hw x (hp (Q.trim x)),?_⟩
  · linarith only [ha (Q.trim x),Q.aux_nonneg]
  rw [expect_add_distrib,Fintype.expect_const,Q.trim_mean]
  exact add_le_add ht le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice WindowPrice.Mux Cone Finset Filter
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype D] [Fintype E] [Finite X] [Nonempty X] [Fintype J]
  {Q : Mux K A J (D ⊕ E) N}
  {C c b : ℝ} {ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ}

set_option maxHeartbeats 2200000 in
theorem enlarge_arch (ho : Q.Ordinary) (hC : Q.Envelope C)
    (ha : arch Q.mainPart ρ c b) :
    pin_arch Q (Q.augmented C c ρ) c (b+Q.auxiliaryCost) := by
  intro ε he
  obtain ⟨U,B,f,M,hm,hb,h⟩ := ha ε he
  refine ⟨fun σ => (U σ).attach E,fun σ => (B σ).attach E,f,M,hm,
    fun σ => Panel.attach_triangular Q (hb σ),?_⟩
  letI useMain (a : ℝ) : Fintype (Q.mainPart.Assign a) := Fintype.ofFinite _
  letI useFull (a : ℝ) : Fintype (Q.Assign a) := Fintype.ofFinite _
  intro δ hd
  filter_upwards [h δ hd] with n hn
  obtain ⟨W,R,hR,hh⟩ := hn
  refine ⟨W,fun σ => R σ+Q.auxiliaryCost,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    linarith only [hR]
  intro σ τ hτ s hs w hw
  have hmain (i : D) (j : Fin (N+1)) : ‖Q.mainPoint n w (.inl ⟨i,j⟩)‖ = Real.exp (ρ σ i j) :=
    hw (.inl i) (some j)
  exact Q.attach_bound n τ w s (U σ) (B σ) _ (f σ) ho hC hτ hw
    (hh σ τ hτ s hs _ hmain)

end Goldbach.Arithmetic.Glass.Realization
end

/-!
# 两组列在同一页上的总价

辅助列分别用自己的首层预算和分母收入抵消对数项。
两组共享一次参数趋于无穷的极限。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Quadratic NumberField Filter Finset Real
open scoped Classical BigOperators

variable {K X J D E : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype D] [Fintype E] [Fintype X] [Nonempty X] [Fintype J]
  (Q : Mux K A J (D ⊕ E) N) (C c : ℝ)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (σ : K →+* ℂ)

def auxConstant (C : ℝ) := 2 + log (C+1) - eulerMascheroniConstant/2

def auxItem (i : E) := Q.weight (.inr i)*auxConstant C +
  ∑ j : Fin N, Q.amount (.inr i) j.succ * log 2

def auxTotal := ∑ i, Q.auxItem C i

theorem auxiliary_column (i : E) :
    2*Q.weight (.inr i) +
      Q.weight (.inr i)*PowerPrice.lossRate (Q.penalties c (.inr i)) -
      ((∑ j, Q.amount (.inr i) j * Q.augmented C c ρ σ (.inr i) j) +
        Q.weight (.inr i)*(1*log ‖σ (Q.win (.inr i)).d‖)) =
    Q.auxItem C i + exp (-2*c)/2 := by
  rw [penalties,PowerPrice.term (Q.weight_pos _) c,Fin.sum_univ_succ,Q.amount_first]
  simp only [augmented,Sum.elim_inr,Fin.cases_zero,Fin.cases_succ,mul_neg,sum_neg_distrib,
    auxItem,auxHead,PowerPrice.alpha,auxConstant]
  ring

theorem auxiliary_sum :
    Q.auxiliaryCost + (∑ i : E, Q.weight (.inr i)*PowerPrice.lossRate (Q.penalties c (.inr i))) -
      ((∑ i : E, ∑ j, Q.amount (.inr i) j * Q.augmented C c ρ σ (.inr i) j) +
        ∑ i : E, Q.weight (.inr i)*(1*log ‖σ (Q.win (.inr i)).d‖)) =
    Q.auxTotal C + noiseLoss E c := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => Q.auxiliary_column C c ρ σ i
  simpa only [auxiliaryCost,auxTotal,noiseLoss,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul] using h

theorem main_dues (ho : Q.Ordinary) :
    (∑ i : D, Q.weight (.inl i)*(1*log ‖σ (Q.win (.inl i)).d‖)) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp [(ho i).2]

theorem split_cost (ho : Q.Ordinary) :
    Q.auxiliaryCost + Q.fine_budget (Q.penalties c) -
      (Q.rebate (Q.augmented C c ρ σ) + Q.dueAt 1 σ) =
    Q.mainPart.fine_budget (Q.mainPart.penalties c) - Q.mainPart.rebate (ρ σ) +
      Q.auxTotal C + noiseLoss E c := by
  rw [fine_budget,rebate,dueAt,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Q.main_dues σ ho,zero_add]
  have h := Q.auxiliary_sum C c ρ σ
  change Q.auxiliaryCost + (Q.mainPart.fine_budget (Q.mainPart.penalties c) +
    ∑ i : E, Q.weight (.inr i)*PowerPrice.lossRate (Q.penalties c (.inr i))) -
    (Q.mainPart.rebate (ρ σ) +
      (∑ i : E, ∑ j, Q.amount (.inr i) j * Q.augmented C c ρ σ (.inr i) j) +
      ∑ i : E, Q.weight (.inr i)*(1*log ‖σ (Q.win (.inr i)).d‖)) = _
  linarith only [h]

variable [DecidableEq D] {I : Type} {B : Chain D N} {g : D → I}

theorem total_account (ho : Q.Ordinary) (hb : B.last = Q.mainPart.endBlock)
    (ht : Q.mainPart.Tracks B (ρ σ) c g) :
    (Q.mainPart.quoted σ B + Q.auxiliaryCost) + Q.fine_budget (Q.penalties c) -
      (Q.rebate (Q.augmented C c ρ σ) + Q.dueAt 1 σ) =
    Q.mainPart.total σ B + Q.auxTotal C + (noiseLoss D c + noiseLoss E c) := by
  linarith only [Q.split_cost C c ρ σ ho,ht.account σ hb]

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice WindowPrice.Mux Cone Finset Filter
open Gauss.Quadratic
open scoped Classical BigOperators Topology

variable {K X J D E I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} {N : ℕ} [Fintype X] [Nonempty X] [Fintype D] [Fintype E]
  [DecidableEq D] [Fintype J]
  {Q : Mux K A J (D ⊕ E) N} {B : (K →+* ℂ) → Chain D N}
  {g : D → I} (he : ∀ σ, (B σ).last = Q.mainPart.endBlock)
  (h : ∀ (c : ℝ) (σ : K →+* ℂ), ∃ ρ, Q.mainPart.Tracks (B σ) ρ c g)
  {C : ℝ} (ho : Q.Ordinary) (hC : Q.Envelope C)
  (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (hs : ∀ i t, Q.start i = Q.start t)
  (hw : ∀ i, (Q.win i).cut.J = (Q.win i).cut.I)
  (hv : Q.Covered V)

include he h ho hC hs hw hv

set_option maxHeartbeats 1900000 in
theorem mixed_offsets (c : ℝ) :
    Cascade.net Z.Z Z.v₀ hk V Q (Q.discount κ) ≤
      κ * (bill Q.mainPart B + Q.auxTotal C + (Mux.noiseLoss D c + Mux.noiseLoss E c)) := by
  choose ρ hr using h c
  have hp := Z.pin_joint Q V hk (Q.augmented C c ρ) c _ hs hw hv
    (enlarge_arch ho hC (actual_arch hr))
  have ha := expect_congr (s := univ) rfl fun σ _ => Q.total_account C c ρ σ ho (he σ) (hr σ)
  simp only [expect_sub_distrib,expect_add_distrib,Fintype.expect_const,quoteMean,bill] at ha hp ⊢
  exact hp.trans_eq (congrArg (κ * ·) ha)

theorem mixed_price :
    Cascade.net Z.Z Z.v₀ hk V Q (Q.discount κ) ≤ κ * (bill Q.mainPart B + Q.auxTotal C) := by
  have ha := (Mux.offset_limit (D := D)).add (Mux.offset_limit (D := E))
  have ht : Tendsto (fun c : ℝ =>
      κ * (bill Q.mainPart B + Q.auxTotal C + (Mux.noiseLoss D c + Mux.noiseLoss E c))) atTop
      (𝓝 (κ * (bill Q.mainPart B + Q.auxTotal C))) := by
    simpa only [add_zero] using (ha.const_add (bill Q.mainPart B + Q.auxTotal C)).const_mul κ
  exact ge_of_tendsto ht (Eventually.of_forall
    (Z.mixed_offsets he h ho hC V hk hs hw hv))

end Goldbach.Arithmetic.Glass.Realization
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Sensor Cone Finset Real
open scoped Classical BigOperators

variable {K X D E : Type} [Field K] [NumberField K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype D] [Fintype E]
  (Q : Mux K A Unit (D ⊕ E) 1) (q g : Factor) (n : ℕ) (C : ℝ)

def auxRate := (1-q.val)*Mux.auxConstant C + q.val * log 2

def auxPrice := ∑ i : E, Q.weight (.inr i)*auxRate q C

def auxTail := ∑ i : E, Q.weight (.inr i)*Mux.auxConstant C

theorem shares :
    (∑ j, (g * share q n j).val)*(1-q.val) = g.val*(1-q.val^n) := by
  change (∑ j : Fin n, g.val*q.val^j.val)*(1-q.val) = _
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun k => q.val^k),mul_assoc,geom_sum_mul_neg]

theorem main_chain :
    (chain Q q g n).mainPart = chain Q.mainPart q g n := rfl

variable (same : ∀ i, ratio (Q.base i) = q.val)
include same

theorem aux_scaled (i : E) :
    (chain Q q g n).auxItem C i =
      (∑ j, (g * share q n j).val) * (Q.weight (.inr i)*auxRate q C) +
        g.val*q.val^n * (Q.weight (.inr i)*Mux.auxConstant C) := by
  have h₀ : (chain Q q g n).weight (.inr i) = g.val*Q.weight (.inr i) := by
    rw [← Mux.amount_first,amount_eq Q q g n same,Fin.val_zero,pow_zero,mul_one]
  have ht :
      (∑ j : Fin n, (chain Q q g n).amount (.inr i) j.succ * log 2) =
      (∑ j, (g * share q n j).val) * (q.val * Q.weight (.inr i) * log 2) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [big Q q g n same]; ring
  rw [Mux.auxItem,h₀,ht,auxRate]
  have h := congrArg (fun t => t*(Q.weight (.inr i)*Mux.auxConstant C)) (shares q g n)
  linarith only [h]

theorem aux_scaled_total :
    (chain Q q g n).auxTotal C =
      (∑ j, (g * share q n j).val) * auxPrice Q q C + g.val*q.val^n * auxTail Q C := by
  rw [Mux.auxTotal,auxPrice,auxTail,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => aux_scaled Q q g n C same i

end Goldbach.Arithmetic.Cascade
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Sensor Finset Filter Cascade
open Gauss.Quadratic
open scoped Classical BigOperators

variable {K X D E I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} [Fintype X] [Nonempty X] [Fintype D] [Fintype E] [DecidableEq D]
  {Q : Mux K A Unit (D ⊕ E) 1} {q : Factor} {R : (K →+* ℂ) → Node D}
  {tag : D → I} (U : ∀ σ, Page Q.mainPart q (R σ) tag)
  (same : ∀ i, ratio (Q.base i) = q.val)
  (hw : ∀ i, (Q.win i).cut.J = (Q.win i).cut.I)
  (ho : Q.Ordinary) {C : ℝ} (hC : Q.Envelope C)
  (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (hv : Q.Covered V)

include U same hw ho hC hv

set_option maxHeartbeats 2000000 in
theorem mixed_chain (g : Factor) (n : ℕ) :
    net Z.Z Z.v₀ hk V (chain Q q g n) (Q.discount κ) ≤
      (∑ j, (g * share q n j).val) * (κ * (ticket Q.mainPart q R + auxPrice Q q C)) +
        g.val * q.val^n * (κ * (tailCost Q.mainPart + auxTail Q C)) := by
  have he : (chain Q q g n).Envelope C := ⟨hC.nonneg,hC.signal⟩
  have h := Z.mixed_price (Q := chain Q q g n)
    (B := fun σ => series Q.mainPart q g n (R σ)) (g := tag)
    (fun _ => rfl) (fun c σ => ⟨_,(U σ).tuned g n c⟩) ho he V hk
    (fun _ _ => rfl) hw hv
  rw [main_chain,aux_scaled_total Q q g n C same] at h
  simp only [bill,fun σ => fee_eq Q.mainPart q g n (R σ) σ (U σ),
    expect_add_distrib,Fintype.expect_const,← mul_expect] at h
  refine h.trans_eq ?_
  rw [ticket]
  ring

variable [Finite X] in
def mixedWitness (Q : Mux K A Unit (D ⊕ E) 1) (q : Factor) (r : ℝ) :=
  ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
    (∑ j, (g * share q (m+1) j).val) * r + g.val * q.val^m * T <
      net Z.Z Z.v₀ hk V (chain Q q g (m+1)) (Q.discount κ)

theorem mixed_collapse {r : ℝ} (h : Z.mixedWitness V hk Q q r) :
    r < κ * (ticket Q.mainPart q R + auxPrice Q q C) := by
  obtain ⟨m,g,hg⟩ := (h (q.val*(κ*(tailCost Q.mainPart + auxTail Q C)))).exists
  have h₁ := hg.trans_le (Z.mixed_chain U same hw ho hC V hk hv g (m+1))
  rw [pow_succ,← mul_assoc g.val,mul_assoc (g.val*q.val^m)] at h₁
  have hp : 0 < ∑ j, (g * share q (m+1) j).val :=
    sum_pos (fun j _ => (g * share q (m+1) j).property) univ_nonempty
  exact (mul_lt_mul_iff_right₀ hp).mp (lt_of_add_lt_add_right h₁)

end Goldbach.Arithmetic.Glass.Realization
end
end FileGBAuxFee

section FileGBDoubleRate
/-!
# 为同一套母窗加上辅助读数

主窗仍按母带合并。辅助窗已逐个处在共同公比上，
其两种顶满足逐窗折扣。只对共用的纯观测部分做一次搬运。
-/

noncomputable section
namespace Goldbach.Arithmetic.Companion
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus Filter NumberField Finset
open EqualEdge Cascade
open scoped Classical BigOperators

structure Family (K : Type) [Field K] {X : Type} (A : Env X) (q : Factor) (κ : ℝ) where
  L : Type
  [fi : Fintype L]
  win : L → Win K A
  band : L → Band
  high : L → ℝ
  low : L → ℝ
  full : ∀ i, (win i).cut.J = (win i).cut.I
  same : ∀ i, ratio (band i) = q.val
  drop : ∀ i, high i + bump (band i) (-κ * (win i).tau) ≤ low i
  C : ℝ
  nonneg : 0 ≤ C
  bounded : ∀ (σ : K →+* ℂ) i x, Real.exp (win i).tau * ‖σ ((win i).x x)‖ ≤ C*‖σ (win i).d‖

namespace Family
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {q : Factor} {κ : ℝ}
  (S : Family K A q κ)

instance : Fintype S.L := S.fi

def readout (v : S.L → ℝ) := ∑ i, Test.win (S.win i) (S.band i) (v i)

def top := S.readout S.high

def bottom := S.readout S.low

def supplement := ∑ i, (S.win i).cut.I.mass / (S.band i).lo * auxRate q S.C

def Covered (V : Finset (FinPlace K)) := ∀ i v, v ∉ V → v.abv (S.win i).d = 1

end Family

section
variable {K X D E : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {I : E → Band} {h κ : ℝ}
  (G : Grid h I) (e : D → E) (w : D → Win K A) (t : D → ℝ)
  {u : Factor} (S : Family K A u κ)
  (B : Literal.Copy A) (a : TapList B.Y)

abbrev Both := Concert.Column G e ⊕ S.L

def signal : Both G e S → Win K B.env :=
  Sum.elim (fun i => (w i.1).pull B.pure) (fun i => (S.win i).pull B.pure)

def strip : Both G e S → Band :=
  Sum.elim (fun i => G.strip (Concert.index G e i)) S.band

def level (v : S.L → ℝ) : Both G e S → ℝ :=
  Sum.elim (fun i => t i.1) v

def mixed : Mux K B.env Unit (Both G e S) 1 :=
  Mux.solo a (signal G e w S B) (strip G e S) (level G e t S S.high)

theorem project :
    (mixed G e w t S B a).mainPart = Concert.solo G e w t B a := rfl

theorem bound :
    (mixed G e w t S B a).Envelope S.C :=
  ⟨S.nonneg,fun σ i x => S.bounded σ i (B.proj x)⟩

theorem support {V : Finset (FinPlace K)} (hd : ∀ i, (w i).d = 1) (hv : S.Covered V) :
    (mixed G e w t S B a).Covered V := by
  rintro (i|i) v h
  · change v.abv (w i.1).d = 1
    simp [hd]
  exact hv i v h

theorem drop (hz : ∀ i, (w i).tau = 0) (i : Both G e S) :
    level G e t S S.high i + bump (strip G e S i) ((mixed G e w t S B a).discount κ i) ≤
      level G e t S S.low i := by
  cases i with
  | inl i =>
    change t i.1 + bump _ (-κ*(w i.1).tau) ≤ t i.1
    simp [hz,bump]
  | inr i => exact S.drop i

variable [Fintype D]

def parts (p : Test K B.env) (v : S.L → ℝ) :=
  test p (signal G e w S B) (strip G e S) (level G e t S v)

theorem cost (p : Test K B.env) (v : S.L → ℝ)
    {v₀ : FinPlace K} {γ : ℝ} {b : TestPrice K} (hb : b.At v₀ γ) :
    b.cost (p + (Concert.whole G e w t + S.readout v).pull B.pure) =
      b.cost (parts G e w t S B p v) := by
  have he := Concert.cost G e w t B (p + (S.readout v).pull B.pure) hb
  rw [map_add,add_comm ((Concert.whole G e w t).pull B.pure),← add_assoc,he]
  refine congrArg b.cost ?_
  rw [Concert.parts,parts,test,test,Fintype.sum_sum_type]
  simp only [Family.readout,map_sum,Test.win,Test.pull_run,Cmd.pull]
  rw [add_right_comm,add_assoc]
  rfl

end

variable {K X D E : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {I : E → Band} {h κ : ℝ}
  (G : Grid h I) (e : D → E) (w : D → Win K A) (t : D → ℝ)
  (S : Family K A (Offer.rate (h := h)) κ)
  (B : Literal.Copy A) (a : TapList B.Y)

theorem same (i : Both G e S) :
    ratio ((mixed G e w t S B a).base i) = (Offer.rate (h := h)).val := by
  cases i with
  | inl i => exact G.ratio_eq (Concert.index G e i)
  | inr i => exact S.same i

variable [Fintype D]

theorem invoice :
    auxPrice (mixed G e w t S B a) (Offer.rate (h := h)) S.C = S.supplement := rfl

variable (p : Test K A) (V : Finset (FinPlace K)) (hk : 0 < κ) (Z : Glass.Realization K)

set_option maxHeartbeats 1400000 in
theorem attain [Profiles] (hp : p.Taps) (hz : ∀ i, (w i).tau = 0)
    {c : ℝ} (hc : c < Literal.bill Z.actual V
      (Concert.whole G e w t + S.top) (Concert.whole G e w t + S.bottom) p κ) :
    ∃ (B : Literal.Copy A) (a : TapList B.Y),
      Z.mixedWitness V hk (mixed G e w t S B a) (Offer.rate (h := h)) c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨B,r,hr,hl,hh⟩ := Literal.reduce Z.actual V hk _ _ p hp hd'
  obtain ⟨a,ha⟩ := bare r hr hl
  have hf : Fits (mixed G e w t S B a) (parts G e w t S B r S.high)
      (parts G e w t S B r S.low) ((mixed G e w t S B a).discount κ) :=
    fits r (signal G e w S B) (strip G e S) (level G e t S S.high) (level G e t S S.low)
      _ ha (drop G e w t S B a hz)
  have he : d < Glass.difference (parts G e w t S B r S.high) (parts G e w t S B r S.low)
      V Z.actual κ := by
    simpa only [Literal.bill,Glass.difference,Family.top,Family.bottom,
      cost G e w t S B r S.high Z.actual.C_transfer,
      cost G e w t S B r S.low Z.actual.C_transfer,
      fun v => cost G e w t S B r S.high (Z.actual.W_transfer v hk)] using hh
  refine ⟨B,a,fun T => ?_⟩
  filter_upwards [Offer.tail _ (Offer.below G) T _ _ hd] with n hn
  obtain ⟨g,hg⟩ := Cascade.reach _ _ (n+1) (same G e w t S B a) Z.Z Z.v₀ Z.sheet hk V hf he
  exact ⟨g,(hn g).trans_lt hg⟩

end Goldbach.Arithmetic.Companion
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus.Quote
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype D] [Fintype E]
  {b n : ℕ} {h ω κ : ℝ} {Z : E → Band} {I : Sector}
  {a : D → Path n → E → ℕ} {G : Grid h Z}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {R : D → Leaf K b}
  (U : Quote a G s R) (F : D → Pack K b I)
  (z : ∀ i, Path n → Goldbach.Arithmetic.Fan.Source (F i).env (R i) ω) (H : ℝ)
  (S : Companion.Family K (env F) (Offer.rate (h := h)) κ)
  (B : Literal.Copy (env F)) (t : TapList B.Y)
  (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) (hL : ∀ σ, ComplexEmbedding.IsConj σ (L σ).c)
  (T : Glass.Realization K) (V : Finset (FinPlace K)) (hk : 0 < κ)
  (hv : S.Covered V)

include hL hv

set_option maxRecDepth 4200 in
set_option maxHeartbeats 2400000 in
theorem panel_mixed (ho : 0 < ω) (Γ : ℝ) {r : ℝ}
    (hr : T.mixedWitness V hk
      (Companion.mixed G (portAt a) (win a s F z) (fun _ => H) S B t)
      (Offer.rate (h := h)) r) :
    r < κ * (U.price L Γ ω + S.supplement) := by
  letI := Fintype.ofFinite B.Y
  let W := U.pattern F z H B t ho
  let Q := Companion.mixed G (portAt a) (win a s F z) (fun _ => H) S B t
  have hw : ∀ i, (Q.win i).cut.J = (Q.win i).cut.I := by
    rintro (i|i)
    · rfl
    exact S.full i
  have hs : Q.Ordinary := fun _ => ⟨rfl,rfl⟩
  have hq : Q.Covered V :=
    Companion.support G (portAt a) (win a s F z) (fun _ => H) S B t (fun _ => rfl) hv
  have h₁ := T.mixed_collapse (Q := Q) (fun σ => W.page (L σ))
    (Companion.same G (portAt a) (win a s F z) (fun _ => H) S B t) hw hs
    (Companion.bound G (portAt a) (win a s F z) (fun _ => H) S B t) V hk hq hr
  refine h₁.trans_le (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hk.le)
  refine W.ticket_bound L Γ ?_ (panel_aligned a G s F z H B t L U.disjoint U.unit hL)
  intro i
  exact (sample_avg a G s F z H B t i).trans_le (U.average_le _ _)

include hk in
set_option maxRecDepth 5100 in
set_option maxHeartbeats 2200000 in
theorem mixed_cost [Profiles] (ho : 0 < ω) (p : Test K (env F)) (hp : p.Taps)
    (hm : ∀ i, (F i).mark = ∑ j, (z i j).sheet s (a i j) G.mother H) :
    let m := p + bundle F (fun i => (F i).mark)
    Glass.difference (m + S.top) (m + S.bottom) V T.actual κ ≤
      κ * (U.price L gamma0 ω + S.supplement) := by
  dsimp only
  rw [unite a G s F z H hm,add_assoc p,add_assoc p]
  by_contra! hh
  obtain ⟨B,t,ht⟩ := Companion.attain G (portAt a) (win a s F z) (fun _ => H)
    S p V hk T hp (fun _ => rfl) hh
  exact (lt_irrefl _) (U.panel_mixed F z H S B t L hL T V hk hv ho gamma0 ht)

end Goldbach.Arithmetic.Terminal.Chorus.Quote
end

/-!
# 主带和辅助带允许不同公比

主列沿 n 页串接。把每个较窄的辅助列复制 n 次，
第 i 个副本在第 i 页读取信号，其余页的读数等于底。
所有副本都沿自己的公比串接，保留统一的页面偏移量。
-/

noncomputable section
namespace Goldbach.Arithmetic.Padding
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor ProbeCalculus Finset Cascade
open scoped Classical BigOperators

variable {K X D E : Type} [Field K] [NumberField K] {A : Env X}
  (Q : Mux K A Unit (D ⊕ E) 1) (q u g : Factor) (n : ℕ)
  (V : Finset (FinPlace K)) (κ : ℝ)

def quiet (w : Win K A) (B : Band) :=
  -(∑ v ∈ V, |bump B (w.slope v κ)|)

theorem quiet_nonpos (w : Win K A) (B : Band) :
    quiet V κ w B ≤ 0 := neg_nonpos.mpr (sum_nonneg fun _ _ => abs_nonneg _)

theorem quiet_below (w : Win K A) (B : Band) {a : ℝ} (ha : a ∈ B)
    {v : FinPlace K} (hv : v ∈ V) :
    quiet V κ w B + w.slope v κ/a ≤ 0 := by
  have h := (bound ha (w.slope v κ)).trans ((le_abs_self _).trans
    (single_le_sum (f := fun b => |bump B (w.slope b κ)|) (fun _ _ => abs_nonneg _) hv))
  unfold quiet
  linarith only [h]

abbrev Col (D E : Type) (n : ℕ) := D ⊕ E × Fin n

def project : Col D E n → D ⊕ E := Sum.elim Sum.inl (fun p => .inr p.1)

def place (s : Fin n) : D ⊕ E → Col D E n := Sum.elim Sum.inl (fun e => .inr (e,s))

theorem project_place (s : Fin n) (i : D ⊕ E) : project n (place n s i) = i := by
  cases i <;> rfl

def source (e : E) (j : Fin n) :=
  ((Q.stretch (g * share q n j)).base (.inr e)).scale
    (u.val^j.val) (pow_pos u.property _)

def base : Col D E n → Band :=
  Sum.elim (fun d => (Q.stretch g).base (.inl d)) (fun z => source Q q u g n z.1 z.2)

def ceiling (i : Col D E n) (s : Fin n) :=
  match i with
  | .inl d => (Q.stretch (g * share q n s)).top (.inl d) 0
  | .inr (e,k) =>
    if k = s then (Q.stretch (g * share q n s)).top (.inr e) 0
    else quiet V κ (Q.win (.inr e)) (bandAt (base Q q u g n (.inr (e,k))) s.val)

def expand : Mux K A (Fin n) (Col D E n) n where
  off := (chain Q q g n).off
  off_pos := (chain Q q g n).off_pos
  tap := (chain Q q g n).tap
  win i := Q.win (project n i)
  base := base Q q u g n
  start _ := n + (1:ℝ)
  start_gt _ := lt_add_one _
  page _ j := j
  page_off _ _ := rfl
  top := ceiling Q q u g n V κ

theorem main :
    (expand Q q u g n V κ).mainPart = chain Q.mainPart q g n := rfl

theorem head_top (s : Fin n) (i : D ⊕ E) :
    (expand Q q u g n V κ).top (place n s i) s =
      (Q.stretch (g * share q n s)).top i 0 := by
  change ceiling Q q u g n V κ (place n s i) s = _
  cases i <;> simp [place,ceiling]

variable (hq : ∀ i, ratio (Q.base (.inl i)) = q.val)
  (hu : ∀ e, ratio (Q.base (.inr e)) = u.val)
include hq hu

theorem head_band (s : Fin n) (i : D ⊕ E) :
    (expand Q q u g n V κ).band (place n s i) s =
      (Q.stretch (g * share q n s)).base i := by
  cases i with
  | inl d =>
    exact at_page Q.mainPart q g n hq d s
  | inr e =>
    change bandAt (source Q q u g n e s) s.val = _
    let B := (Q.stretch (g * share q n s)).base (.inr e)
    have hb : ratio B = u.val := by simp [B,Mux.stretch,hu]
    change bandAt (B.scale _ _) _ = B
    apply Band.ext <;> simp [bandAt,hb,← mul_assoc,(pow_pos u.property s.val).ne']

variable [Finite X] [Nonempty X] [Fintype D] [Fintype E]
  {b : ℝ} {v : FinPlace K} (L : ScaledModel v b) (δ : D ⊕ E → ℝ)

theorem head_slot (s : Fin n) (i : D ⊕ E) :
    (expand Q q u g n V κ).slot L (δ ∘ project n) (place n s i) s =
      ((Q.stretch (g * share q n s)).win i).read L
        ((Q.stretch (g * share q n s)).base i) ((Q.stretch (g * share q n s)).top i 0)
        (δ i + ((Q.stretch (g * share q n s)).win i).slope v b) := by
  rw [Mux.slot,head_band Q q u g n V κ hq hu,head_top,Function.comp_apply,project_place]
  simp only [expand,project_place,Mux.stretch,Mux.win_scale] <;> rfl

omit hq hu in
theorem silent (cold : (b = 0 ∧ ∀ i, δ i ≤ 0) ∨ (b = κ ∧ v ∈ V ∧ δ = 0))
    (s : Fin n) (i : Col D E n) (hi : i ≠ place n s (project n i)) :
    (expand Q q u g n V κ).slot L (δ ∘ project n) i s = ⊥ := by
  rw [Mux.slot]
  change (Q.win (project n i)).read L (bandAt (base Q q u g n i) s.val)
    (ceiling Q q u g n V κ i s) (δ (project n i) + (Q.win (project n i)).slope v b) = _
  have ht : ceiling Q q u g n V κ i s =
      quiet V κ (Q.win (project n i)) (bandAt (base Q q u g n i) s.val) := by
    rcases i with d|⟨e,k⟩
    · exact False.elim (hi rfl)
    have h : k ≠ s := fun he => hi (by subst k; rfl)
    simp [ceiling,h,project]
  rw [ht]
  letI : Profiles := @profiles (@bose Cone.costs)
  rcases cold with ⟨rfl,hδ⟩ | ⟨rfl,hv,rfl⟩
  · refine Win.read_bot_of_nonpos L _ (quiet_nonpos ..) ?_
    rw [Win.slope_zero,add_zero]
    apply hδ
  rw [Pi.zero_apply,zero_add]
  exact Win.read_bot L _ (fun _ ha => quiet_below V _ _ _ ha hv)

set_option maxHeartbeats 950000 in
theorem cost (cold : (b = 0 ∧ ∀ i, δ i ≤ 0) ∨ (b = κ ∧ v ∈ V ∧ δ = 0)) :
    (expand Q q u g n V κ).cost L (δ ∘ project n) =
      ∑ j, (Q.stretch (g * share q n j)).cost L δ := by
  refine sum_congr rfl fun s _ => ?_
  rw [Mux.solo_cost]
  congr 2
  rw [Mux.solo_read,Mux.read]
  refine congrArg (_ ⊔ ·) (le_antisymm
    (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
    (Finset.sup_le fun i _ => ?_))
  · split
    · next hj =>
        change j = s at hj
        subst j
        by_cases hi : i = place n s (project n i)
        · let k := project n i
          refine Finset.le_sup_of_le (mem_univ k) ?_
          change i = place n s k at hi
          rw [hi,head_slot Q q u g n V κ hq hu] <;> exact le_rfl
        rw [silent Q q u g n V κ L δ cold s i hi]
        exact bot_le
    · exact bot_le
  refine Finset.le_sup_of_le (mem_univ (place n s i)) (Finset.le_sup_of_le (mem_univ s) ?_)
  rw [ite_eq_left (by rfl),head_slot Q q u g n V κ hq hu] <;> exact le_rfl

end Goldbach.Arithmetic.Padding
end

noncomputable section
namespace Goldbach.Arithmetic.Padding
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor ProbeCalculus Finset Cascade
open scoped Classical BigOperators

variable {K X D E : Type} [Field K] [NumberField K] {A : Env X}
  [Finite X] [Nonempty X] [Fintype D] [Fintype E]
  (Q : Mux K A Unit (D ⊕ E) 1) (q u g : Factor) (n : ℕ)
  (hq : ∀ i, ratio (Q.base (.inl i)) = q.val) (hu : ∀ e, ratio (Q.base (.inr e)) = u.val)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)
  (v₀ : FinPlace K) (hz : Z.WindowProtocol) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))
  {t b : Test K A} (hf : Fits Q t b (Q.discount κ))

include hq hu hz hf

theorem cold :
    (expand Q q u g n V κ).cost (Z.coldLab v₀) 0 =
      ∑ j, (g * share q n j).val * (frozen Z v₀ (g * share q n j)).testPrice.cost t := by
  refine (cost Q q u g n V κ hq hu (Z.coldLab v₀) 0 (.inl ⟨rfl,fun _ => le_rfl⟩)).trans ?_
  refine sum_congr rfl fun j _ => ?_
  rw [Glass.stretch Z v₀ Q hz,hf.plain]

include hk in
theorem upper :
    (expand Q q u g n V κ).cost (Z.coldLab v₀) ((expand Q q u g n V κ).discount κ) ≤
      ∑ j, (g * share q n j).val * (frozen Z v₀ (g * share q n j)).testPrice.cost b := by
  have hd (i) : Q.discount κ i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (Q.win i).nonneg
  refine (cost Q q u g n V κ hq hu (Z.coldLab v₀)
    (Q.discount κ) (.inl ⟨rfl,hd⟩)).trans_le ?_
  refine sum_le_sum fun j _ => ?_
  rw [Glass.stretch Z v₀ Q hz]
  exact mul_le_mul_of_nonneg_left (hf.raised _) (g * share q n j).property.le

theorem warm (v : FinPlace K) (hv : v ∈ V) :
    Z.mean v κ (fun z => (expand Q q u g n V κ).cost (Z.thermalLab hk z) 0) =
      ∑ j, (g * share q n j).val * (thermal Z v hk (g * share q n j)).cost t := by
  have he (z : Z.Z v κ) :
      (expand Q q u g n V κ).cost (Z.thermalLab hk z) 0 =
        ∑ j, (g * share q n j).val *
          (scaledWarm Z v hk (g * share q n j) z).testPrice.cost t := by
    refine (cost Q q u g n V κ hq hu (Z.thermalLab hk z) 0 (.inr ⟨rfl,hv,rfl⟩)).trans ?_
    refine sum_congr rfl fun j _ => ?_
    rw [Glass.stretch_v Z Q hz,hf.plain]
  simp only [he,Mean.sum,Mean.mul]
  rfl

theorem lift :
    (∑ j, (g * share q n j).val * Glass.point Z v₀ t b V hk (g * share q n j)) ≤
      net Z v₀ hk V (expand Q q u g n V κ) ((expand Q q u g n V κ).discount κ) := by
  unfold net
  rw [cold Q q u g n hq hu Z v₀ hz V hf]
  refine le_trans (le_of_eq ?_) (sub_le_sub le_rfl (sub_le_sub
    (upper Q q u g n hq hu Z v₀ hz hk V hf) le_rfl))
  simp only [Glass.point,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 2
  all_goals
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v hv => ?_
    simp only [warm Q q u g n hq hu Z hz hk V hf v hv,Finset.mul_sum,mul_left_comm]

theorem reach [Profiles] [NeZero n] {c : ℝ}
    (hc : c < Glass.difference t b V (Glass.system Z v₀ hz) κ) :
    ∃ a : Factor, (∑ j, (a * share q n j).val) * c <
      net Z v₀ hk V (expand Q q u a n V κ) ((expand Q q u a n V κ).discount κ) := by
  obtain ⟨a,ha⟩ := Glass.witness Z v₀ hz t b V hk (share q n) hc
  exact ⟨a,ha.trans_le (lift Q q u a n hq hu Z v₀ hz hk V hf)⟩

end Goldbach.Arithmetic.Padding
end

/-!
# 辅助列总费用与页数无关

辅助列的原公比为 u，主公比为 q，且 q < u < 1。
单列内部用 u 的几何和，副本之间用 q/u 的几何和。
-/
noncomputable section
namespace Goldbach.Arithmetic.Padding
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor ProbeCalculus Finset Cascade Real
open scoped Classical BigOperators

variable {K X D E : Type} [Field K] [NumberField K] {A : Env X}
  (Q : Mux K A Unit (D ⊕ E) 1) (q u g : Factor) (n : ℕ)
  (V : Finset (FinPlace K)) (κ C : ℝ)

def sidePrice (u : Factor) (C : ℝ) := |Mux.auxConstant C| + (1-u.val)⁻¹ * log 2

def rate (q u : Factor) (C : ℝ) := (1-q.val/u.val)⁻¹ * sidePrice u C

theorem side_nonneg (hl : u.val < 1) : 0 ≤ sidePrice u C := by
  exact add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hl.le))
    (log_nonneg (by norm_num)))

theorem rate_nonneg (hqu : q.val < u.val) (hl : u.val < 1) : 0 ≤ rate q u C :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one u.property).mpr hqu).le))
    (side_nonneg u C hl)

theorem geometric {x : ℝ} (hx : 0 < x) (ht : x < 1) :
    ∑ i : Fin n, x^i.val ≤ (1-x)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x^i),← one_div,le_div_iff₀ (sub_pos.mpr ht),
    geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx.le _)

theorem later (hl : u.val < 1) : ∑ i : Fin n, u.val^(i.val+1) ≤ (1-u.val)⁻¹ := by
  refine le_trans (sum_le_sum ?_) (geometric n u.property hl)
  intro i _
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_pos u.property _).le hl.le

theorem weight (z : E × Fin n) :
    (expand Q q u g n V κ).weight (.inr z) =
      g.val * (q.val/u.val)^z.2.val * Q.weight (.inr z.1) := by
  change (Q.win (.inr z.1)).cut.I.mass / (source Q q u g n z.1 z.2).lo = _
  simp only [source,Mux.stretch,Mux.base_scale,Band.lo_scale,share,Positive.val_mul,
    Mux.weight,div_pow]
  have hu := u.property
  have hq := q.property
  have hg := g.property
  have hb := (Q.base (.inr z.1)).pos
  field_simp <;> ring

variable (hu : ∀ e, ratio (Q.base (.inr e)) = u.val)
include hu

theorem amount (z : E × Fin n) (j : Fin (n+1)) :
    (expand Q q u g n V κ).amount (.inr z) j =
      (expand Q q u g n V κ).weight (.inr z) * u.val^j.val := by
  have hr : ratio ((expand Q q u g n V κ).base (.inr z)) = u.val := by
    change ratio (source Q q u g n z.1 z.2) = _
    simp [source,Mux.stretch,hu]
  rw [Mux.amount,Mux.freq,bandAt_lo,hr,Mux.weight,div_div_eq_mul_div]
  ring

theorem column (hl : u.val < 1) (z : E × Fin n) :
    (expand Q q u g n V κ).auxItem C z ≤
      g.val * (q.val/u.val)^z.2.val * Q.weight (.inr z.1) * sidePrice u C := by
  rw [← weight Q q u g n V κ z,Mux.auxItem,sidePrice,mul_add,← mul_assoc]
  have hp := ((expand Q q u g n V κ).weight_pos (.inr z)).le
  refine add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hp) ?_
  simp_rw [amount Q q u g n V κ hu,Fin.val_succ]
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (later u n hl) hp)
    (log_nonneg (by norm_num))

variable [Fintype E]

def costCap := ∑ e : E, Q.weight (.inr e) * rate q u C

omit hu in
theorem cap_nonneg (hqu : q.val < u.val) (hl : u.val < 1) :
    0 ≤ costCap Q q u C :=
  sum_nonneg fun e _ => mul_nonneg (Q.weight_pos _).le (rate_nonneg q u C hqu hl)

theorem expanded_bound (hqu : q.val < u.val) (hl : u.val < 1) :
    (expand Q q u g n V κ).auxTotal C ≤ g.val * costCap Q q u C := by
  rw [Mux.auxTotal,Fintype.sum_prod_type,costCap,mul_sum]
  refine sum_le_sum fun e _ => le_trans
    (sum_le_sum fun j _ => column Q q u g n V κ C hu hl (e,j)) ?_
  simp only [← sum_mul,← mul_sum]
  rw [rate]
  refine le_trans ?_ (le_of_eq (show
    g.val * (1-q.val/u.val)⁻¹ * Q.weight (.inr e) * sidePrice u C = _ by ring))
  have hw := (Q.weight_pos (.inr e)).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric n (div_pos q.property u.property)
      ((div_lt_one u.property).mpr hqu)) g.property.le) hw) (side_nonneg u C hl)

theorem first_share [NeZero n] (hqu : q.val < u.val) (hl : u.val < 1) :
    (expand Q q u g n V κ).auxTotal C ≤
      (∑ j, (g * share q n j).val) * costCap Q q u C := by
  refine (expanded_bound Q q u g n V κ C hu hqu hl).trans
    (mul_le_mul_of_nonneg_right ?_ (cap_nonneg Q q u C hqu hl))
  have h := single_le_sum (f := fun j => (g * share q n j).val)
    (fun j _ => (g * share q n j).property.le) (mem_univ (0 : Fin n))
  simpa [share] using h

end Goldbach.Arithmetic.Padding
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Sensor Finset Filter Cascade
open Gauss.Quadratic
open scoped Classical BigOperators

variable {K X D E I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} [Fintype X] [Nonempty X] [Fintype D] [Fintype E] [DecidableEq D]
  {Q : Mux K A Unit (D ⊕ E) 1} {q u : Factor} {R : (K →+* ℂ) → Node D}
  {tag : D → I} (U : ∀ σ, Page Q.mainPart q (R σ) tag)
  (hu : ∀ e, ratio (Q.base (.inr e)) = u.val)
  (hqu : q.val < u.val) (hl : u.val < 1)
  (hw : ∀ i, (Q.win i).cut.J = (Q.win i).cut.I)
  (ho : Q.Ordinary) {C : ℝ} (hC : Q.Envelope C)
  (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (hv : Q.Covered V)

include U hu hqu hl hw ho hC hv

set_option maxRecDepth 3900 in
set_option maxHeartbeats 2000000 in
theorem padded_chain (g : Factor) (n : ℕ) [NeZero n] :
    let P := Padding.expand Q q u g n V κ
    net Z.Z Z.v₀ hk V P (P.discount κ) ≤
      (∑ j, (g * share q n j).val) *
        (κ * (ticket Q.mainPart q R + Padding.costCap Q q u C)) +
      g.val * q.val^n * (κ * tailCost Q.mainPart) := by
  intro P
  have he : P.Envelope C := ⟨hC.nonneg,fun σ i x => hC.signal σ i.1 x⟩
  have h := Z.mixed_price (Q := P)
    (B := fun σ => series Q.mainPart q g n (R σ)) (g := tag)
    (fun _ => rfl) (fun c σ => ⟨_,(U σ).tuned g n c⟩) ho he V hk
    (fun _ _ => rfl) (fun i => hw (Padding.project n i)) (fun i => hv (Padding.project n i))
  have ha := Padding.first_share Q q u g n V κ C hu hqu hl
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) hk.le)).trans_eq ?_
  dsimp only [P]
  rw [Padding.main]
  simp only [bill,fun σ => fee_eq Q.mainPart q g n (R σ) σ (U σ),
    expect_add_distrib,Fintype.expect_const,← mul_expect]
  rw [ticket]
  ring

variable [Finite X] in
def paddedWitness (Q : Mux K A Unit (D ⊕ E) 1) (q u : Factor) (r : ℝ) :=
  ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
    let P := Padding.expand Q q u g (m+1) V κ
    (∑ j, (g * share q (m+1) j).val) * r + g.val * q.val^m * T <
      net Z.Z Z.v₀ hk V P (P.discount κ)

theorem padded_collapse {r : ℝ} (h : Z.paddedWitness V hk Q q u r) :
    r < κ * (ticket Q.mainPart q R + Padding.costCap Q q u C) := by
  obtain ⟨m,g,hg⟩ := (h (q.val*(κ*tailCost Q.mainPart))).exists
  have h₁ := hg.trans_le (Z.padded_chain U hu hqu hl hw ho hC V hk hv g (m+1))
  rw [pow_succ,← mul_assoc g.val,mul_assoc (g.val*q.val^m)] at h₁
  have hp : 0 < ∑ j, (g * share q (m+1) j).val :=
    sum_pos (fun j _ => (g * share q (m+1) j).property) univ_nonempty
  exact (mul_lt_mul_iff_right₀ hp).mp (lt_of_add_lt_add_right h₁)

end Goldbach.Arithmetic.Glass.Realization
end

/-!
# 不同公比的辅助读数和共同母窗

把较窄的辅助窗直接加入同一次有限位差价估计。
先定主窗、辅助窗公比和共轭信号的共同上界，再送辅助窗的起点到无穷。
-/
noncomputable section
namespace Goldbach.Arithmetic.Companion
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus Filter NumberField Finset
open EqualEdge Cascade
open scoped Classical BigOperators

def Family.extra {K X : Type} [Field K] {A : Env X} {u : Factor} {κ : ℝ}
    (S : Family K A u κ) (q : Factor) :=
  ∑ i, (S.win i).cut.I.mass / (S.band i).lo * Padding.rate q u S.C

variable {K X D E : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {I : E → Band} {h κ : ℝ}
  (G : Grid h I) (e : D → E) (w : D → Win K A) (t : D → ℝ)
  {u : Factor} (S : Family K A u κ)
  (B : Literal.Copy A) (a : TapList B.Y)

variable [Fintype D]

theorem quote_eq :
    Padding.costCap (mixed G e w t S B a) (Offer.rate (h := h)) u S.C =
      S.extra (Offer.rate (h := h)) := rfl

variable (p : Test K A) (V : Finset (FinPlace K)) (hk : 0 < κ) (Z : Glass.Realization K)

set_option maxHeartbeats 1400000 in
theorem padded [Profiles] (hp : p.Taps) (hz : ∀ i, (w i).tau = 0)
    {c : ℝ} (hc : c < Literal.bill Z.actual V
      (Concert.whole G e w t + S.top) (Concert.whole G e w t + S.bottom) p κ) :
    ∃ (B : Literal.Copy A) (a : TapList B.Y),
      Z.paddedWitness V hk (mixed G e w t S B a) (Offer.rate (h := h)) u c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨B,r,hr,hl,hh⟩ := Literal.reduce Z.actual V hk _ _ p hp hd'
  obtain ⟨a,ha⟩ := bare r hr hl
  have hf : Fits (mixed G e w t S B a) (parts G e w t S B r S.high)
      (parts G e w t S B r S.low) ((mixed G e w t S B a).discount κ) :=
    fits r (signal G e w S B) (strip G e S) (level G e t S S.high) (level G e t S S.low)
      _ ha (drop G e w t S B a hz)
  have he : d < Glass.difference (parts G e w t S B r S.high) (parts G e w t S B r S.low)
      V Z.actual κ := by
    simpa only [Literal.bill,Glass.difference,Family.top,Family.bottom,
      cost G e w t S B r S.high Z.actual.C_transfer,
      cost G e w t S B r S.low Z.actual.C_transfer,
      fun v => cost G e w t S B r S.high (Z.actual.W_transfer v hk)] using hh
  refine ⟨B,a,fun T => ?_⟩
  filter_upwards [Offer.tail _ (Offer.below G) T _ _ hd] with n hn
  obtain ⟨g,hg⟩ := Padding.reach (mixed G e w t S B a) (Offer.rate (h := h)) u (n+1)
    (fun i => G.ratio_eq (Concert.index G e i)) S.same Z.Z Z.v₀ Z.sheet hk V hf he
  exact ⟨g,(hn g).trans_lt hg⟩

end Goldbach.Arithmetic.Companion
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus.Quote
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype D] [Fintype E]
  {b n : ℕ} {h ω κ : ℝ} {Z : E → Band} {I : Sector}
  {a : D → Path n → E → ℕ} {G : Grid h Z}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {R : D → Leaf K b}
  (U : Quote a G s R) (F : D → Pack K b I)
  (z : ∀ i, Path n → Goldbach.Arithmetic.Fan.Source (F i).env (R i) ω) (H : ℝ)
  {u : Factor} (S : Companion.Family K (env F) u κ)
  (B : Literal.Copy (env F)) (t : TapList B.Y)
  (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) (hL : ∀ σ, ComplexEmbedding.IsConj σ (L σ).c)
  (T : Glass.Realization K) (V : Finset (FinPlace K)) (hk : 0 < κ)
  (hv : S.Covered V) (hqu : (Offer.rate (h := h)).val < u.val) (hl : u.val < 1)

include hL hv hqu hl

set_option maxRecDepth 4200 in
set_option maxHeartbeats 2400000 in
theorem panel_padded (ho : 0 < ω) (Γ : ℝ) {r : ℝ}
    (hr : T.paddedWitness V hk
      (Companion.mixed G (portAt a) (win a s F z) (fun _ => H) S B t)
      (Offer.rate (h := h)) u r) :
    r < κ * (U.price L Γ ω + S.extra (Offer.rate (h := h))) := by
  letI := Fintype.ofFinite B.Y
  let W := U.pattern F z H B t ho
  let Q := Companion.mixed G (portAt a) (win a s F z) (fun _ => H) S B t
  have hw : ∀ i, (Q.win i).cut.J = (Q.win i).cut.I := by
    rintro (i|i)
    · rfl
    exact S.full i
  have hs : Q.Ordinary := fun _ => ⟨rfl,rfl⟩
  have hq : Q.Covered V :=
    Companion.support G (portAt a) (win a s F z) (fun _ => H) S B t (fun _ => rfl) hv
  have h₁ := T.padded_collapse (Q := Q) (u := u) (fun σ => W.page (L σ))
    S.same hqu hl hw hs
    (Companion.bound G (portAt a) (win a s F z) (fun _ => H) S B t) V hk hq hr
  refine h₁.trans_le (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hk.le)
  refine W.ticket_bound L Γ ?_ (panel_aligned a G s F z H B t L U.disjoint U.unit hL)
  intro i
  exact (sample_avg a G s F z H B t i).trans_le (U.average_le _ _)

include hk in
set_option maxRecDepth 5100 in
set_option maxHeartbeats 2200000 in
theorem paired_cost [Profiles] (ho : 0 < ω) (p : Test K (env F)) (hp : p.Taps)
    (hm : ∀ i, (F i).mark = ∑ j, (z i j).sheet s (a i j) G.mother H) :
    let m := p + bundle F (fun i => (F i).mark)
    Glass.difference (m + S.top) (m + S.bottom) V T.actual κ ≤
      κ * (U.price L gamma0 ω + S.extra (Offer.rate (h := h))) := by
  dsimp only
  rw [unite a G s F z H hm,add_assoc p,add_assoc p]
  by_contra! hh
  obtain ⟨B,t,ht⟩ := Companion.padded G (portAt a) (win a s F z) (fun _ => H)
    S p V hk T hp (fun _ => rfl) hh
  exact (lt_irrefl _) (U.panel_padded F z H S B t L hL T V hk hv hqu hl ho gamma0 ht)

end Goldbach.Arithmetic.Terminal.Chorus.Quote
end
end FileGBDoubleRate
