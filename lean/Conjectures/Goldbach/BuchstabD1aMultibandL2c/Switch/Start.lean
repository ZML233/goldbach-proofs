import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.FeeWord

/- SPDX-License-Identifier: Apache-2.0
Ordered rows for the three odd ranks. The slot labels are indexed from
the smallest upwards. The face list starts with the adjacent order rows
from the largest coordinate downwards.
-/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace EXBrick.SW613.Cones

def capValue (lo hi : ℕ) := min 201000 (max hi (386800-lo))

def capRow (n lo hi : ℕ) : Row := ⟨capValue lo hi, B^n⟩

def firstRows (n lo hi : ℕ) : List Row :=
  match n with
  | 3 => [⟨105312291668557186697918027683670432318895095400549111254310977536,22300745198530623141535718272648361505980416⟩,
      ⟨22300745198530623141535718272648361505980416,4722366482869645213696⟩,
      ⟨613000,105312291668557186697940328428868962942036645285921208224752599040⟩,
      ⟨210624583337114373395880656857737925884073304738941865058440839168,1273118⟩,
      capRow 3 lo hi]
  | 5 => [⟨2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976,497323236409786642155382248146820840100456150797347717440463976893159497012533375533056⟩,
      ⟨497323236409786642155382248146820840100456150797347717440463976893159497012533375533056,105312291668557186697918027683670432318895095400549111254310977536⟩,
      ⟨105312291668557186697918027683670432318895095400549111254310977536,22300745198530623141535718272648361505980416⟩,
      ⟨22300745198530623141535718272648361505980416,4722366482869645213696⟩,
      ⟨613000,2348542582773833227889977920025746814017838036468758360104578125623334801701011849477237443802989461160067072⟩,
      ⟨4697085165547666455779955840051493628035676072937516720209156251246669603402023698954489054705427531255775232,1273118⟩,
      capRow 5 lo hi,
      ⟨613000,2348542582773833227889977920025746814017838247093341697218951521437089423843345864125878359529114999340400640⟩]
  | 7 => [⟨52374249726338269920211035149241586435466272736689036631732661889538140742474792878132321477214466514414186946040961136147476104734166288853256441430016,11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287315896631296⟩,
      ⟨11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287315896631296,2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976⟩,
      ⟨2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976,497323236409786642155382248146820840100456150797347717440463976893159497012533375533056⟩,
      ⟨497323236409786642155382248146820840100456150797347717440463976893159497012533375533056,105312291668557186697918027683670432318895095400549111254310977536⟩,
      ⟨105312291668557186697918027683670432318895095400549111254310977536,22300745198530623141535718272648361505980416⟩,
      ⟨22300745198530623141535718272648361505980416,4722366482869645213696⟩,
      ⟨613000,52374249726338269920222125828018069694904588741968191740379635527817564034522288814292816431204049121484472467000179395471715146815455706130033498128384⟩,
      ⟨104748499452676539840444251656036139389809177483936383480759271055635128069044577628585632862408098242968944934000358790943430293645078511708675931897856,1273118⟩,
      capRow 7 lo hi,
      ⟨613000,52374249726338269920222125828018069694904593439053357288046091306281434376786556923502426687405301138779261440292453038285196060675007057446681433866240⟩,
      ⟨613000,52374249726338269920222125828018069694904588741968191740379635527817564034522288814293027055787386235857868280754801537805729795456371432255571678461952⟩]
  | _ => []

def Window (ν : ℝ) (n lo hi : ℕ) (u X : Fin n → ℝ) (t : ℝ) : Prop :=
  0.0699 ≤ ν ∧ ν ≤ 0.33334 ∧ (lo:ℝ) ≤ (ν-0.00002)*1000000 ∧
  (ν-0.00002)*1000000 ≤ (hi:ℝ) ∧ (∀ i : Fin n, i.val=0 → u i=t) ∧
  (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) ∧
  ¬ Star.Fits ν (univ.val.map u) t

structure Piece (n : ℕ) where
  ps : Fin (n+1) → ℕ
  roots : Fin (n+1) → ℕ
  det : ℕ

def Piece.Valid {n : ℕ} (p : Piece n) : Prop :=
  (∀ i, pointOK n (p.ps i) = true) ∧ (∀ i, dataOK n (p.ps i) (p.roots i) = true) ∧
  |(Volume.affine (fun i => point n (p.ps i))).det| ≤
    (p.det:ℝ) / ∏ i, (denom n (p.ps i):ℝ)

def Piece.cost {n : ℕ} (p : Piece n) := feeWord n p.ps p.roots p.det

def Cover (n lo hi : ℕ) (rs : List Row) (w : ℕ) : Prop :=
  ∃ L : List (Piece n), (∀ p ∈ L, p.Valid) ∧ (L.map Piece.cost).sum ≤ w ∧
    ∀ (ν : ℝ) (u X : Fin n → ℝ) (t : ℝ), Window ν n lo hi u X t →
      (∀ r ∈ rs, 0 ≤ r.eval X) → ∃ p ∈ L, Hull (fun i => point n (p.ps i)) X

variable {n lo hi w : ℕ} {ν : ℝ}

private theorem cap_value_bound (hlo : (lo:ℝ) ≤ (ν-0.00002)*1000000)
    (hhi : (ν-0.00002)*1000000 ≤ (hi:ℝ)) (hν : ν ≤ 0.33334)
    {x : ℝ} (hx : x ≤ min 0.201 (Star.firstCap ν)) :
    1000000*x ≤ (capValue lo hi:ℝ) := by
  have hl : lo ≤ 386800 := by
    have : (lo:ℝ) ≤ 386800 := by linarith
    exact_mod_cast this
  rw [capValue,Nat.cast_min,Nat.cast_max,Nat.cast_sub hl,le_min_iff]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hx
  constructor
  · norm_num
    linarith
  rw [Star.firstCap,le_max_iff] at h₂
  rw [le_max_iff]
  rcases h₂ with he|he
  · left
    linarith
  · right
    norm_num
    linarith

private theorem cap_digits (lo hi j : ℕ) :
    Packed.d B (capValue lo hi) j = if j = 0 then capValue lo hi else 0 := by
  have h : capValue lo hi < B := (min_le_left _ _).trans_lt (by decide : 201000 < B)
  cases j with
  | zero => simp [Packed.d,Nat.mod_eq_of_lt h]
  | succ k =>
    have hp : capValue lo hi < B^(k+1) :=
      h.trans_le (Nat.le_self_pow (by omega) _)
    simp [Packed.d,Nat.div_eq_of_lt hp]

private theorem cap_coeff (n lo hi j : ℕ) :
    (capRow n lo hi).coeff j = (if j=0 then (capValue lo hi:ℝ) else 0) -
      (Packed.d B (B^n) j:ℝ) := by
  simp only [Row.coeff,capRow,cap_digits]
  split <;> simp

private structure StartBounds (n lo hi : ℕ) (X : Fin n → ℝ) : Prop where
  inc : StrictMono X
  cap : ∀ i, X i ≤ (capValue lo hi:ℝ)
  odd : ∀ i : Fin n, Odd (Ici i).card → (∑ j ∈ Ici i, X j) + 2*X i ≤ 613000
  upper : ∀ i : Fin n, i.val=0 → (∑ j, X j) + 2*X i ≤ 613000
  lower : ∀ i : Fin n, i.val=0 → 1273118 ≤ 2*(∑ j, X j) + 7*X i

private theorem start_bounds (hn : n ≤ 7) {u X : Fin n → ℝ} {t : ℝ}
    (hw : Window ν n lo hi u X t)
    (ha : ∀ i, u i ≤ min 0.201 (Star.firstCap ν))
    (hc : ∀ i : Fin n, Odd (Ici i).card → (∑ j ∈ Ici i, u j) + 2*u i ≤ 0.613)
    (hlo : 0 ≤ 0.613 - (∑ i, u i) - 2*t)
    (hhi : 0.613 - (∑ i, u i) - 2*t < 1.5*t - 0.02356)
    (hx : StrictMono X) : StartBounds n lo hi X := by
  obtain ⟨_,hν,hl,hr,ht,hX,_⟩ := hw
  have hs (F : Finset (Fin n)) : (∑ i ∈ F, X i) ≤ 1000000 * ∑ i ∈ F, u i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (hX i).1
  refine ⟨hx,fun i => (hX i).1.trans (cap_value_bound hl hr hν (ha i)),?_,?_,?_⟩
  · intro i hi
    linarith only [hs (Ici i),hc i hi,(hX i).1]
  · intro i hi
    linarith only [hs univ,hlo,ht i hi,(hX i).1]
  · intro i hi
    have hs' : 1000000 * (∑ j, u j) ≤ (∑ j, X j) + (n:ℝ)*0.0001 := by
      rw [mul_sum]
      simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => (hX j).2)
    have hn' : (n:ℝ) ≤ 7 := by exact_mod_cast hn
    linarith only [hs',hhi,ht i hi,(hX i).2,hn']

private theorem sum3 (X : Fin 3 → ℝ) : (∑ i, X i) = X 0 + X 1 + X 2 := by
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, add_assoc]
  <;> rfl

private theorem eval3 (r : Row) (X : Fin 3 → ℝ) :
    r.eval X = r.coeff 0 + r.coeff 1 * X 0 + r.coeff 2 * X 1 + r.coeff 3 * X 2 := by
  rw [Row.eval,sum3]
  simp only [add_assoc]
  <;> rfl

set_option maxHeartbeats 1500000 in
private theorem rows3 {X : Fin 3 → ℝ} (h : StartBounds 3 lo hi X) :
    ∀ r ∈ firstRows 3 lo hi, 0 ≤ r.eval X := by
  intro r hr
  simp only [firstRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [eval3]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2
    norm_num
    linarith only [h.inc (show (1 : Fin 3) < 2 by decide)]
  · rw [eval3]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 0 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2
    norm_num
    linarith only [h.inc (show (0 : Fin 3) < 1 by decide)]
  · rw [eval3]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 2
    norm_num
    have he := h.upper 0 rfl
    rw [sum3] at he
    linarith only [he]
  · rw [eval3]
    change 0 ≤ (((0:ℕ):ℝ)-((1273118:ℕ):ℝ)) + (((9:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2
    norm_num
    have he := h.lower 0 rfl
    rw [sum3] at he
    linarith only [he]
  · rw [eval3]
    simp only [cap_coeff]
    norm_num [Packed.d,B]
    linarith only [h.cap 2]

private theorem sum5 (X : Fin 5 → ℝ) : (∑ i, X i) = X 0 + X 1 + X 2 + X 3 + X 4 := by
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, add_assoc]
  <;> rfl

private theorem eval5 (r : Row) (X : Fin 5 → ℝ) :
    r.eval X = r.coeff 0 + r.coeff 1 * X 0 + r.coeff 2 * X 1 + r.coeff 3 * X 2 + r.coeff 4 * X 3 + r.coeff 5 * X 4 := by
  rw [Row.eval,sum5]
  simp only [add_assoc]
  <;> rfl

set_option maxHeartbeats 1500000 in
private theorem rows5 {X : Fin 5 → ℝ} (h : StartBounds 5 lo hi X) :
    ∀ r ∈ firstRows 5 lo hi, 0 ≤ r.eval X := by
  intro r hr
  simp only [firstRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval5]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4
    norm_num
    linarith only [h.inc (show (3 : Fin 5) < 4 by decide)]
  · rw [eval5]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 2 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4
    norm_num
    linarith only [h.inc (show (2 : Fin 5) < 3 by decide)]
  · rw [eval5]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4
    norm_num
    linarith only [h.inc (show (1 : Fin 5) < 2 by decide)]
  · rw [eval5]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 0 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4
    norm_num
    linarith only [h.inc (show (0 : Fin 5) < 1 by decide)]
  · rw [eval5]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 4
    norm_num
    have he := h.upper 0 rfl
    rw [sum5] at he
    linarith only [he]
  · rw [eval5]
    change 0 ≤ (((0:ℕ):ℝ)-((1273118:ℕ):ℝ)) + (((9:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4
    norm_num
    have he := h.lower 0 rfl
    rw [sum5] at he
    linarith only [he]
  · rw [eval5]
    simp only [cap_coeff]
    norm_num [Packed.d,B]
    linarith only [h.cap 4]
  · rw [eval5]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 4
    norm_num
    have he := h.odd 2 (by decide)
    have heq : Ici (2 : Fin 5) = ({2,3,4} : Finset (Fin 5)) := by decide
    rw [heq] at he
    norm_num [Finset.sum_insert] at he
    linarith only [he]

private theorem sum7 (X : Fin 7 → ℝ) : (∑ i, X i) = X 0 + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 := by
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, add_assoc]
  <;> rfl

private theorem eval7 (r : Row) (X : Fin 7 → ℝ) :
    r.eval X = r.coeff 0 + r.coeff 1 * X 0 + r.coeff 2 * X 1 + r.coeff 3 * X 2 + r.coeff 4 * X 3 + r.coeff 5 * X 4 + r.coeff 6 * X 5 + r.coeff 7 * X 6 := by
  rw [Row.eval,sum7]
  simp only [add_assoc]
  <;> rfl

set_option maxHeartbeats 1500000 in
private theorem rows7 {X : Fin 7 → ℝ} (h : StartBounds 7 lo hi X) :
    ∀ r ∈ firstRows 7 lo hi, 0 ≤ r.eval X := by
  intro r hr
  simp only [firstRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 5 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (5 : Fin 7) < 6 by decide)]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 4 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (4 : Fin 7) < 5 by decide)]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (3 : Fin 7) < 4 by decide)]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 2 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (2 : Fin 7) < 3 by decide)]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (1 : Fin 7) < 2 by decide)]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 0 + (((1:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    linarith only [h.inc (show (0 : Fin 7) < 1 by decide)]
  · rw [eval7]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 6
    norm_num
    have he := h.upper 0 rfl
    rw [sum7] at he
    linarith only [he]
  · rw [eval7]
    change 0 ≤ (((0:ℕ):ℝ)-((1273118:ℕ):ℝ)) + (((9:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 4 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 5 + (((2:ℕ):ℝ)-((0:ℕ):ℝ)) * X 6
    norm_num
    have he := h.lower 0 rfl
    rw [sum7] at he
    linarith only [he]
  · rw [eval7]
    simp only [cap_coeff]
    norm_num [Packed.d,B]
    linarith only [h.cap 6]
  · rw [eval7]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 6
    norm_num
    have he := h.odd 4 (by decide)
    have heq : Ici (4 : Fin 7) = ({4,5,6} : Finset (Fin 7)) := by decide
    rw [heq] at he
    norm_num [Finset.sum_insert] at he
    linarith only [he]
  · rw [eval7]
    change 0 ≤ (((613000:ℕ):ℝ)-((0:ℕ):ℝ)) + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 0 + (((0:ℕ):ℝ)-((0:ℕ):ℝ)) * X 1 + (((0:ℕ):ℝ)-((3:ℕ):ℝ)) * X 2 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 3 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 4 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 5 + (((0:ℕ):ℝ)-((1:ℕ):ℝ)) * X 6
    norm_num
    have he := h.odd 2 (by decide)
    have heq : Ici (2 : Fin 7) = ({2,3,4,5,6} : Finset (Fin 7)) := by decide
    rw [heq] at he
    norm_num [Finset.sum_insert] at he
    linarith only [he]

private def tileUnion (L : List (Piece n)) : Set (Fin (n+2) → ℝ) :=
  {z | ∃ p ∈ L, z ∈ locus n p.ps}

private theorem piece_cost (hn : 0 < n) (L : List (Piece n)) (hL : ∀ p ∈ L, p.Valid) :
    ((n+2:ℕ):ℝ≥0∞) * volume (tileUnion L) ≤
      ENNReal.ofReal (((L.map Piece.cost).sum:ℝ) / 10^18) := by
  induction L with
  | nil =>
    have e : tileUnion ([] : List (Piece n)) = ∅ := by ext z; simp [tileUnion]
    rw [e,measure_empty,mul_zero]
    exact bot_le
  | cons p tail ih =>
    obtain ⟨hp,hd,hv⟩ := hL p (List.mem_cons_self ..)
    have h₁ := simplex_fee hn p.ps p.roots p.det hp hd hv
    have h₂ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have e : tileUnion (p::tail) = locus n p.ps ∪ tileUnion tail := by
      ext z
      simp [tileUnion]
    have split (a b : ℝ) : (a+b)/10^18 = a/10^18 + b/10^18 := by
      simp only [div_eq_mul_inv,add_mul]
    rw [e, List.map_cons, List.sum_cons, Nat.cast_add p.cost, split,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left (measure_union_le _ _)
      (bot_le : (0:ℝ≥0∞) ≤ ((n+2:ℕ):ℝ≥0∞))).trans ?_
    rw [mul_add]
    exact add_le_add h₁ h₂

theorem window_price (hn : n=3 ∨ n=5 ∨ n=7) (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (hlo : (lo:ℝ) ≤ (ν-0.00002)*1000000) (hhi : (ν-0.00002)*1000000 ≤ (hi:ℝ))
    (h : Cover n lo hi (firstRows n lo hi) w) :
    ((n+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν n) ≤ ENNReal.ofReal ((w:ℝ)/10^18) := by
  obtain ⟨L,hL,hcost,hcover⟩ := h
  have hn' : 1 < n := by omega
  have hsub : Pyramid.area ν n ⊆ tileUnion L := by
    intro z hz
    obtain ⟨u,X,t,a,r,hu,_,ht,hodd,hΔ,hΔ',_,hcap,hbad,hX,hs,hr,ha,hf,hpow,hz'⟩ := hz
    have hw : Window ν n lo hi u X t := ⟨hν,hν',hlo,hhi,ht,hs,hbad hn'⟩
    have hb := start_bounds (by omega) hw (hcap hn') hodd hΔ hΔ' hX
    have hrw : ∀ row ∈ firstRows n lo hi, 0 ≤ row.eval X := by
      rcases hn with rfl | rfl | rfl
      · exact rows3 hb
      · exact rows5 hb
      · exact rows7 hb
    obtain ⟨p,hp,hull⟩ := hcover ν u X t hw hrw
    exact ⟨p,hp,u,X,t,a,r,hu,ht,hΔ,hs,hr,ha,hf,hpow,hz',hull⟩
  have hμ := measure_mono (μ:=volume) hsub
  refine (mul_le_mul_of_nonneg_left hμ (bot_le : (0:ℝ≥0∞) ≤ ((n+2:ℕ):ℝ≥0∞))).trans
    ((piece_cost (by omega) L hL).trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcost) (by positivity)

end EXBrick.SW613.Cones
end

