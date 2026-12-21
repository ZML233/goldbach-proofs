import Conjectures.ArxivProblems.KendallPerfect.Weights
open Equiv Function Finset
namespace Kendall
noncomputable section
variable {n : ℕ}
namespace Profile

abbrev Tail := ℕ → ℕ → ℕ → ℤ
abbrev Price := ℕ → ℕ → ℕ → ℕ → ℤ

def narrow (x : ℕ) := if x=0 then 0 else if x=1 then 2 else 1

def flagEq (a b : ℕ) : ℕ := if a=b then 1 else 0

def index (a b c d : ℕ) : ℕ :=
  (2 + flagEq a b + flagEq c d - (flagEq a c + flagEq b d)) +
    (if b>c then 5 else 0)

def priced (v : ℕ → ℕ) (y : ℤ) : Price := fun a b c d =>
  if b = 3 ∨ b = c then 0 else (v (index a b c d) : ℤ) - y

def close (P : Price) (z : ℤ) (F : Tail) : Tail := fun a b c =>
  max (F a b c) (P a b c 0 - z +
    max (F b c 0) (P b c 0 0 - z +
      max (F c 0 0) (P c 0 0 0 - z + F 0 0 0)))

def take (P : Price) (x : ℕ) (F : ℕ → Tail) (j : ℕ) (c a b d : ℕ) : ℤ :=
  if c=0 then P a b d 2 + F c b d 2
  else if c=j+1 then P a b d 1 - x + F (c-1) b d 1
  else max (P a b d 2 + F c b d 2) (P a b d 1 - x + F (c-1) b d 1)

def potential (r x : ℕ) (P : Price) : ℕ → ℕ → Tail
  | 0, _ => close P (x*(r+2) : ℕ) (fun a b c => P a b c 3)
  | j+1, c => close P (x*(r+2-(j+1)) : ℕ)
      (take P (x*(r-(j+1-c))) (potential r x P j) j c)

def envelope (r x : ℕ) (y : ℤ) (v : ℕ → ℕ) :=
  potential r x (priced v y) (r+2) 2 3 3 3

def lev (x : Fin 3) := narrow x.val

def energy (h z : ℕ) : W → ℕ
  | [] => 0
  | u :: w =>
    if u.val=0 then z + energy h z w
    else if u.val=1 then energy (h+1) (z+1) w
    else h + energy h (z+1) w

def printSum (P : Price) (a b c : ℕ) : W → ℤ
  | [] => P a b c 3
  | u::w => P a b c (lev u) + printSum P b c (lev u) w

lemma closed_low (P : Price) (z : ℤ) (f : Tail) (a b c : ℕ) :
    f a b c ≤ close P z f a b c := le_max_left _ _

lemma closed_zero {P : Price} (h : P 0 0 0 0 = 0) {z : ℤ} (hz : 0 ≤ z)
    (f : Tail) (a b c : ℕ) :
    P a b c 0 - z + close P z f b c 0 ≤ close P z f a b c := by
  apply le_trans _ (le_max_right _ _)
  unfold close
  rw [h]
  omega

lemma potential_zero (r x : ℕ) {P : Price} (h : P 0 0 0 0 = 0)
    (j c a b d : ℕ) :
    P a b d 0 - ↑(x*(r+2-j)) + potential r x P j c b d 0 ≤
      potential r x P j c a b d := by
  cases j <;> rw [potential] <;> exact closed_zero h (by omega) _ _ _ _

lemma potential_last (r x : ℕ) (P : Price) (c a b d : ℕ) :
    P a b d 3 ≤ potential r x P 0 c a b d := by
  rw [potential]
  exact closed_low _ _ (fun u v w => P u v w 3) _ _ _

lemma potential_big (r x : ℕ) (P : Price) (j c a b d : ℕ) (h : c ≤ j) :
    P a b d 2 + potential r x P j c b d 2 ≤ potential r x P (j+1) c a b d := by
  rw [potential]
  apply le_trans _ (closed_low _ _ _ _ _ _)
  rw [take]
  split_ifs <;> first | exact le_rfl | omega

lemma potential_mid (r x : ℕ) (P : Price) (j c a b d : ℕ) :
    P a b d 1 - ↑(x*(r-(j-c))) + potential r x P j c b d 1 ≤
      potential r x P (j+1) (c+1) a b d := by
  conv_rhs => rw [potential]
  apply le_trans _ (closed_low _ _ _ _ _ _)
  simp only [take,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_add_right,Nat.add_sub_cancel]
  split
  · exact le_rfl
  exact le_max_right _ _

lemma potential_est (r x : ℕ) (P : Price) (hp : P 0 0 0 0 = 0)
    (w : W) (h z a b c : ℕ)
    (hu : h + w.count 1 = r) (hv : z + (w.count 1 + w.count 2) = r+2) :
    printSum P a b c w - (x:ℤ)*energy h z w ≤
      potential r x P (w.count 1 + w.count 2) (w.count 2) a b c := by
  induction w generalizing h z a b c with
  | nil => simpa [printSum,energy] using potential_last r x P 0 a b c
  | cons u w ih =>
    fin_cases u
    · have h0 := ih h z b c 0 (by simpa using hu) (by simpa using hv)
      have he := potential_zero r x hp (w.count 1+w.count 2) (w.count 2) a b c
      simp at hv
      rw [show r+2-(w.count 1+w.count 2)=z by omega,Nat.cast_mul] at he
      simp [printSum,energy,lev,narrow]
      linarith only [h0,he]
    · simp at hu hv
      have h0 := ih (h+1) (z+1) b c 2 (by omega) (by omega)
      have he := potential_big r x P (w.count 1+w.count 2) (w.count 2) a b c (by omega)
      simp [printSum,energy,lev,narrow]
      rw [show w.count 1+1+w.count 2=w.count 1+w.count 2+1 by omega]
      linarith only [h0,he]
    · simp at hu hv
      have h0 := ih h (z+1) b c 1 (by omega) (by omega)
      have he := potential_mid r x P (w.count 1+w.count 2) (w.count 2) a b c
      rw [show r-(w.count 1+w.count 2-w.count 2)=h by omega,Nat.cast_mul] at he
      simp [printSum,energy,lev,narrow]
      rw [←Nat.add_assoc]
      linarith only [h0,he]

def kind : W → ℕ
  | [] => 3
  | u::_ => lev u

def change (a b : ℕ) : ℕ := if a=3 ∨ a=b then 0 else 1

def turns : ℕ → W → ℕ
  | _, [] => 0
  | a, u::w => change a (lev u) + turns (lev u) w

def leadN (u : Fin 3) : W → List W
  | [] => []
  | v::l => if u=v then [] else [v::u::l]

def nb : W → List W
  | [] => []
  | u::w => leadN u w ++ (nb w).map (List.cons u)

def around (V : ℕ → ℕ → ℕ) (k t j : ℕ) :=
  V (if j<5 then k+1 else k-1) (t+j % 5-2)

def stream (P : Price) (a : ℕ) : W → ℤ
  | u::v::w => P a (lev u) (lev v) (kind w) + stream P (lev u) (v::w)
  | _ => 0

lemma lev_ne (x : Fin 3) : lev x ≠ 3 := by fin_cases x <;> decide

lemma lev_inj : Injective lev := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

lemma print_stream (P : Price) (v : Fin 3) (u : Fin 3) (a : ℕ) (w : W) :
    printSum P a (lev u) (lev v) w = stream P a (u::v::w) := by
  induction w generalizing a u v with
  | nil => simp [printSum,stream,kind]
  | cons d w ih =>
    rw [printSum,stream,kind,ih]

lemma start_stream (v : ℕ → ℕ) (y : ℤ) (w : W) :
    printSum (priced v y) 3 3 3 w = stream (priced v y) 3 w := by
  rcases w with _|⟨a,_|⟨b,w⟩⟩
  · simp [printSum,stream,priced]
  · simp [printSum,stream,priced]
  rw [printSum,printSum,print_stream]
  simp only [priced,true_or,↓reduceIte,zero_add]

def cost (h z : ℕ) (u : Fin 3) :=
  if u.val=0 then z else if u.val=1 then 0 else h

def nextH (h : ℕ) (u : Fin 3) := if u.val=1 then h+1 else h
def nextZ (z : ℕ) (u : Fin 3) := if u.val=0 then z else z+1

lemma energy_head (u : Fin 3) (w : W) (h z : ℕ) :
    energy h z (u::w) = cost h z u + energy (nextH h u) (nextZ z u) w := by
  fin_cases u <;> simp [energy,cost,nextH,nextZ]

lemma energy_diff {u v : Fin 3} (ne : u ≠ v) (w : W) (h z : ℕ) :
    (lev u > lev v ∧ energy h z (v::u::w)+1=energy h z (u::v::w)) ∨
    (¬lev u > lev v ∧ energy h z (v::u::w)=energy h z (u::v::w)+1) := by
  fin_cases u <;> fin_cases v <;> simp [lev,narrow,energy] at ne ⊢ <;> omega

lemma turns_last (u : Fin 3) (w : W) :
    turns (lev u) w + flagEq (lev u) (kind w) =
      turns 3 w + (if w=[] then 0 else 1) := by
  cases w with
  | nil => simp [kind,flagEq,lev_ne,turns]
  | cons x w =>
    by_cases e : lev u = lev x <;> simp [turns,kind,change,flagEq,lev_ne,e]; omega

lemma shift_t (a : ℕ) (u v : Fin 3) (w : W) :
    turns a (v::u::w) + 2 = turns a (u::v::w) +
      (2 + flagEq a (lev u) + flagEq (lev v) (kind w) -
      (flagEq a (lev v) + flagEq (lev u) (kind w))) := by
  have h1 := turns_last u w
  have h2 := turns_last v w
  have h3 (x : Fin 3) : change a (lev x) + flagEq a (lev x) = if a=3 then 0 else 1 := by
    by_cases ha : a=3
    · subst a
      simp [change,flagEq,Ne.symm (lev_ne x)]
    simp [change,ha,flagEq]
    split <;> omega
  have h4 : change (lev u) (lev v) = change (lev v) (lev u) := by
    simp only [change,lev_ne,false_or]
    by_cases h : lev u = lev v
    · rw [h]
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  simp only [turns,h4]
  have := h3 u
  have := h3 v
  have hb (x y : ℕ) : flagEq x y ≤ 1 := by unfold flagEq; split <;> decide
  have := hb a (lev v)
  have := hb (lev u) (kind w)
  omega
lemma swapped {u v : Fin 3} (ne : u ≠ v) (w : W) (V : ℕ → ℕ → ℕ)
    (k t h z a : ℕ) :
    around V (k+energy h z (u::v::w)) (t+turns a (u::v::w))
        (index a (lev u) (lev v) (kind w)) =
      V (k+energy h z (v::u::w)) (t+turns a (v::u::w)) := by
  let e := 2 + flagEq a (lev u) + flagEq (lev v) (kind w) -
      (flagEq a (lev v) + flagEq (lev u) (kind w))
  have he : e ≤ 4 := by
    have hq (x y : ℕ) : flagEq x y ≤ 1 := by unfold flagEq;split <;> decide
    have := hq a (lev u)
    have := hq (lev v) (kind w)
    unfold e
    omega
  have eq : turns a (v::u::w) + 2 = turns a (u::v::w) + e := shift_t a u v w
  change around V _ _ (e+(if lev u>lev v then 5 else 0)) = _
  rw [around]
  congr 1
  · rcases energy_diff ne w h z with ⟨g,hg⟩|⟨g,hg⟩
    · rw [ite_eq_left g,ite_eq_right (by omega)]
      omega
    rw [ite_eq_right g,ite_eq_left (by omega)]
    omega
  split <;> omega

lemma sum_step (V : ℕ → ℕ → ℕ) (k t h z a : ℕ) (y : ℤ) (w : W) :
    ((nb w).map fun b => (V (k+energy h z b) (t+turns a b):ℤ) - y).sum =
    stream (priced (around V (k+energy h z w) (t+turns a w)) y) a w := by
  induction w generalizing k t h z a with
  | nil => simp [nb,stream]
  | cons u w ih =>
    rw [nb,List.map_append,List.sum_append,List.map_map]
    have hs := ih (k+cost h z u) (t+change a (lev u)) (nextH h u) (nextZ z u) (lev u)
    simp only [Function.comp_def,energy_head,turns,←Nat.add_assoc] at hs ⊢
    rw [hs]
    cases w with
    | nil => simp [stream,leadN]
    | cons v w =>
      rw [stream,leadN]
      apply congrArg (· + _)
      by_cases hu : u=v
      · subst u
        simp [priced]
      have hn : lev u ≠ lev v := fun e => hu (lev_inj e)
      have hx := swapped hu w V k t h z a
      simp only [energy_head,turns,←Nat.add_assoc] at hx
      simp only [hu,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        priced,lev_ne,hn,or_self,energy_head,turns,←Nat.add_assoc,hx]

def invs (w : W) := energy 0 0 w
def widthN (w : W) := turns 3 w

lemma nb_len (w : W) : (nb w).length = widthN w := by
  unfold widthN
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [nb,List.length_append,List.length_map,ih]
    cases w with
    | nil => simp [leadN,turns,change]
    | cons v w =>
      simp only [leadN,turns,change,lev_ne,true_or,↓reduceIte,zero_add,false_or]
      by_cases h : u=v
      · simp [h]
      have he : ¬lev u = lev v := fun g => h (lev_inj g)
      simp [h,he]

lemma nb_short (w : W) : (nb w).length ≤ w.length - 1 := by
  induction w with
  | nil => simp [nb]
  | cons u w ih =>
    rw [nb,List.length_append,List.length_map]
    cases w with
    | nil => simp [nb,leadN]
    | cons v w =>
      simp only [List.length_cons,leadN] at *
      split <;> simp only [List.length_nil,List.length_cons] <;> omega

lemma nb_perm (w : W) (u : W) (hu : u ∈ nb w) : u.Perm w := by
  induction w generalizing u with
  | nil => simp [nb] at hu
  | cons a w ih =>
    rw [nb,List.mem_append] at hu
    rcases hu with hu|hu
    · cases w with
      | nil => simp [leadN] at hu
      | cons b w =>
        rw [leadN] at hu
        split at hu
        · exact (List.not_mem_nil hu).elim
        rw [List.mem_singleton] at hu
        subst u
        exact List.Perm.swap _ _ _
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact (ih v hv).cons _

lemma nb_dist (w : W) (v : W) (h z : ℕ) (hv : v ∈ nb w) :
    energy h z w + 1 = energy h z v ∨ energy h z v + 1 = energy h z w := by
  induction w generalizing h z v with
  | nil => simp [nb] at hv
  | cons a w ih =>
    rw [nb,List.mem_append] at hv
    rcases hv with hv|hv
    · cases w with
      | nil => simp [leadN] at hv
      | cons b w =>
        rw [leadN] at hv
        split at hv
        · simp at hv
        rw [List.mem_singleton] at hv
        subst v
        obtain ⟨_,he⟩|⟨_,he⟩ := energy_diff (show a ≠ b by assumption) w h z <;> omega
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [energy_head,energy_head]
    have := ih u (nextH h a) (nextZ z a) hu
    omega

lemma tot_sub (l : List W) (F : W → ℤ) (y : ℤ) :
    (l.map (fun w => F w - y)).sum = (l.map F).sum - y*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.cast_add,Nat.cast_one]
    ring

def coarse (V : ℕ → ℕ → ℕ) (w : W) := V (invs w) (widthN w)

lemma sum_control (r x : ℕ) (V : ℕ → ℕ → ℕ) (y : ℤ)
    (w : W) (h1 : w.count 1 = r) (h2 : w.count 2 = 2) :
    ((nb w).map (coarse V)).sum ≤
      envelope r x y (around V (invs w) (widthN w)) +
        (x:ℤ)*invs w + y*widthN w := by
  let Q := around V (invs w) (widthN w)
  have e := potential_est r x (priced Q y) rfl w 0 0 3 3 3 (by omega) (by omega)
  rw [h1,h2,start_stream] at e
  have g := sum_step V 0 0 0 0 3 y w
  simp only [zero_add] at g
  change ((nb w).map fun u => (coarse V u : ℤ)-y).sum = stream (priced Q y) 3 w at g
  rw [tot_sub _ (fun u => (coarse V u:ℤ)),nb_len] at g
  rw [←g] at e
  change _ ≤ envelope r x y Q + (x:ℤ)*energy 0 0 w + y*widthN w
  change _ ≤ envelope r x y Q at e
  have eq : ((nb w).map (fun u => (coarse V u:ℤ))).sum =
      (((nb w).map (coarse V)).sum : ℤ) := by simp [Function.comp_def]
  rw [eq] at e
  omega

def spreadN (f : W → ℤ) (w : W) :=
  ((List.range (w.length-1)).map (fun i => f (exch i w))).sum

lemma spread_cons (f : W → ℤ) (a b : Fin 3) (w : W) :
    spreadN f (a::b::w) = f (b::a::w) + spreadN (fun t => f (a::t)) (b::w) := by
  simp only [spreadN,List.length_cons,Nat.add_sub_cancel,List.range_succ_eq_map,List.map_cons,
    List.map_map,Function.comp_def,exch,List.sum_cons]

lemma spread_eq (f : W → ℤ) (w : W) :
    spreadN f w + ((nb w).length:ℤ)*f w =
    (↑(w.length-1):ℤ)*f w + ((nb w).map f).sum := by
  induction w generalizing f with
  | nil => simp [spreadN,nb]
  | cons a w ih =>
    cases w with
    | nil => simp [spreadN,nb,leadN]
    | cons b w =>
      specialize ih (fun u => f (a::u))
      rw [spread_cons,nb,leadN,List.length_append,List.map_append,List.sum_append,
        List.length_map,List.map_map]
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      by_cases e : a=b
      · subst a
        simp only [↓reduceIte,List.length_nil,List.map_nil,List.sum_nil,Function.comp_def,
          Nat.cast_add,Nat.cast_one,Nat.cast_zero] at ih ⊢
        linarith only [ih]
      simp only [e,↓reduceIte,List.length_nil,List.length_cons,List.map_nil,List.map_cons,
        List.sum_nil,List.sum_cons,Function.comp_def,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at ih ⊢
      linarith only [ih]

lemma act (f : W → ℤ) (w : W) (h : w.length = n+1) :
    action n w f = ((n:ℤ)+1-widthN w)*f w + ((nb w).map f).sum := by
  have a := spread_eq f w
  rw [nb_len,spreadN,h,Nat.add_sub_cancel] at a
  rw [action,Fin.sum_univ_eq_sum_range (fun i => f (exch i w)),←List.toFinset_range,
      List.sum_toFinset _ List.nodup_range]
  linarith only [a]

def signed (n H : ℕ) (X : W → ℤ) (w : W) : ℤ :=
  if invs w % 2 = 0 then n*X w - H else H - n*X w

lemma invs_sign (u v : W) (hv : v ∈ nb u) :
    (invs u % 2 = 0 ↔ invs v % 2 ≠ 0) := by
  have := nb_dist u v 0 0 hv
  unfold invs
  omega

lemma sum_affine (l : List W) (X : W → ℤ) (a b : ℤ) :
    (l.map (fun x => a*X x + b)).sum = a*(l.map X).sum + l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,List.length_cons]
    push_cast
    ring

lemma conservation (w : W) (H : ℕ) (X : W → ℤ) (h : w.length = n+1)
    (he : action n w X = H) :
    (((n:ℤ)+1)-widthN w) * signed (n+1) H X w =
      ((nb w).map (signed (n+1) H X)).sum := by
  rw [act X w h] at he
  rw [signed]
  split
  · rename_i a
    have eq : (nb w).map (signed (n+1) H X) =
        (nb w).map (fun v => (-(↑(n+1:ℕ):ℤ))*X v + H) := by
      apply List.map_congr_left
      intro v hv
      rw [signed,ite_eq_right ((invs_sign _ _ hv).mp a)]
      ring
    rw [eq,sum_affine,nb_len]
    push_cast
    linarith only [congrArg (fun i : ℤ => ((n:ℤ)+1)*i) he]
  · rename_i a
    have eq : (nb w).map (signed (n+1) H X) =
        (nb w).map (fun v => (↑(n+1:ℕ):ℤ)*X v + -(H:ℤ)) := by
      apply List.map_congr_left
      intro v hv
      have : invs v % 2 = 0 := by by_contra hn;exact a ((invs_sign _ _ hv).mpr hn)
      rw [signed,ite_eq_left this]
      ring
    rw [eq,sum_affine,nb_len]
    push_cast
    linarith only [congrArg (fun i : ℤ => ((n:ℤ)+1)*i) he]

lemma peak (L : List W) (Z U : W → ℤ)
    (pos : ∀ w ∈ L, 0 ≤ U w)
    (pp : ∀ w ∈ L, U w < Z w → 0 < U w)
    (a : W) (ha : 0 < U a) (g : U a < Z a) :
    ∃ v, (v ∈ L ∨ v = a) ∧ 0 < U v ∧ U v < Z v ∧
      ∀ w ∈ L, Z w * U v ≤ Z v * U w := by
  induction L generalizing a with
  | nil => exact ⟨a,Or.inr rfl,ha,g,by simp⟩
  | cons b L ih =>
    have p (w : W) (hw : w ∈ L) := pos w (List.mem_cons_of_mem _ hw)
    have q (w : W) (hw : w ∈ L) := pp w (List.mem_cons_of_mem _ hw)
    obtain ⟨v,hv,hvu,hvz,hs⟩ := ih p q a ha g
    have hv' : v ∈ b::L ∨ v=a := hv.imp_left (List.mem_cons_of_mem _)
    by_cases h : Z b * U v ≤ Z v * U b
    · refine ⟨v,hv',hvu,hvz,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact h
      exact hs w hm
    have hu := pos b List.mem_cons_self
    have hb : U b < Z b := by
      by_contra! h'
      apply h
      calc
        _ ≤ U b * U v := mul_le_mul_of_nonneg_right h' hvu.le
        _ = _ := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hvz.le hu
    have hb' := pp b List.mem_cons_self hb
    refine ⟨b,Or.inl List.mem_cons_self,hb',hb,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hm
    · exact le_rfl
    apply Int.le_of_mul_le_mul_right _ hvu
    calc
      Z w * U b * U v = Z w * U v * U b := by ring
      _ ≤ Z v * U w * U b := mul_le_mul_of_nonneg_right (hs w hm) hu
      _ = Z v * U b * U w := by ring
      _ ≤ Z b * U v * U w := mul_le_mul_of_nonneg_right (le_of_not_ge h) (p w hm)
      _ = _ := by ring

lemma barrier {L : List W} (Z : W → ℤ) (U : W → ℕ) (m : ℕ)
    (closed : ∀ w ∈ L, ∀ v ∈ nb w, v ∈ L)
    (he : ∀ w ∈ L, ((m:ℤ)-widthN w)*Z w = ((nb w).map Z).sum)
    (hs : ∀ w ∈ L, Z w ≤ U w ∨ ((nb w).map U).sum < (m-widthN w)*U w)
    (w : W) (hw : w ∈ L) : Z w ≤ U w := by
  by_contra! h
  have pp (v : W) (hv : v ∈ L) (g : (U v : ℤ) < Z v) : (0:ℤ) < U v := by
    have e := (hs _ hv).resolve_left g.not_ge
    by_contra! u
    have : U v = 0 := by omega
    rw [this,mul_zero] at e
    omega
  obtain ⟨v,hv,pu,pz,hi⟩ := peak L Z (fun u => U u) (fun _ _ => by omega) pp w (pp w hw h) h
  have hm : v ∈ L := hv.elim id (fun e => by rw [e];exact hw)
  have h0 := (hs _ hm).resolve_left pz.not_ge
  have hn : widthN v ≤ m := by
    by_contra! a
    rw [Nat.sub_eq_zero_of_le a.le,zero_mul] at h0
    omega
  have q (u : W) (hu : u ∈ nb v) : Z u * (U v:ℤ) ≤ Z v * (U u:ℤ) :=
    hi u (closed _ hm _ hu)
  have hh := List.sum_le_sum (l:=nb v) (f:=fun u => Z u * U v)
    (g:=fun u => Z v * (U u:ℤ)) q
  rw [List.sum_map_mul_right,List.sum_map_mul_left,←he v hm] at hh
  have hh' : ((nb v).map (fun u => (U u:ℤ))).sum < ((m:ℤ)-widthN v)*U v := by
    have hg : (((nb v).map U).sum : ℤ) < ((m:ℤ)-widthN v)*U v := by
      rw [←Nat.cast_sub hn]
      exact_mod_cast h0
    simpa [Function.comp_def] using hg
  have := mul_lt_mul_of_pos_left hh' (pu.trans pz)
  linarith only [this,hh]

def cap (m H k t : ℕ) : ℕ := if k % 2=0 then (H*t)/(m-t) else H

lemma cap_bound {H : ℕ} (w : W) (X : W → ℤ)
    (hx : ∀ v, 0 ≤ X v) (h : w.length = n+1) (he : action n w X = H) :
    signed (n+1) H X w ≤ (cap (n+1) H (invs w) (widthN w):ℤ) := by
  rw [signed,cap]
  split
  · have h1 := nb_short w
    rw [nb_len,h] at h1
    have hp : 0 < n+1-widthN w := by omega
    have hg : (0:ℤ) ≤ ((nb w).map X).sum := by
      apply List.sum_nonneg
      intro i hi
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
      exact hx v
    rw [act X w h] at he
    have h2 : ((n+1:ℕ)*X w-H)*((n:ℤ)+1-widthN w) ≤ (↑(H*widthN w):ℤ) := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (show ((n:ℤ)+1-widthN w)*X w ≤ H by omega)
        (show (0:ℤ) ≤ (n:ℤ)+1 by omega)]
    have hq : H*widthN w < (H*widthN w/(n+1-widthN w)+1)*(n+1-widthN w) :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have h3 : (↑(H*widthN w):ℤ) < ((↑(H*widthN w/(n+1-widthN w)):ℤ)+1)*
        ((n:ℤ)+1-widthN w) := by
      rw [show (n:ℤ)+1-widthN w = (↑(n+1-widthN w):ℤ) by omega]
      exact_mod_cast hq
    by_contra! hb
    have hr : ((↑(H*widthN w/(n+1-widthN w)):ℤ)+1) ≤ (↑(n+1:ℕ):ℤ)*X w-H := by omega
    exact (h2.trans_lt h3).not_ge (mul_le_mul_of_nonneg_right hr (by omega))
  have := mul_nonneg (show (0:ℤ) ≤ ↑(n+1:ℕ) by omega) (hx w)
  omega

def rowActive (r _H : ℕ) (V : ℕ → ℕ → ℕ) (k t x : ℕ) (y : ℤ) : Bool :=
  decide (envelope r x y (around V k t) + (x:ℤ)*k + y*t <
    (↑((2*r+2-t)*V k t):ℤ))

def okBound (r H : ℕ) (V : ℕ → ℕ → ℕ) (k t : ℕ) : Prop :=
  cap (2*r+2) H k t ≤ V k t ∨
  ∃ (x : ℕ) (y : ℤ), rowActive r H V k t x y = true ∨
    envelope r x y (fun _ => 0) + (x:ℤ)*k + y*t < 0

lemma flat {u : Fin 3} {w : W} (h : widthN (u::w)=0) :
    ∀ v ∈ u::w, v=u := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    have hg : change (lev u) (lev a)=0 ∧ turns (lev a) w=0 := by
      simpa [widthN,turns,show change 3 (lev u)=0 by simp [change]] using h
    have e : u=a := by
      apply lev_inj
      by_contra he
      simp [change,lev_ne,he] at hg
    subst u
    have hl : widthN (a::w)=0 := by simp [widthN,turns,change,hg.2]
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · rfl
    exact ih hl v m

lemma two_colors (w : W) (h1 : 0 < w.count 1) (h2 : 0 < w.count 2) :
    0 < widthN w := by
  by_contra! hn
  cases w with
  | nil => simp at h1
  | cons a w =>
    have he := flat (u:=a) (w:=w) (by omega)
    have x := he 1 (List.count_pos_iff.mp h1)
    have y := he 2 (List.count_pos_iff.mp h2)
    exact (show (1:Fin 3) ≠ 2 by decide) (x.trans y.symm)

lemma upper {r H : ℕ} {V : ℕ → ℕ → ℕ} (X : W → ℤ)
    (hr : 0 < r) (hx : ∀ v, 0 ≤ X v)
    (he : ∀ w ∈ orbit (Weights.base r), action (2*r+1) w X = H)
    (hok : ∀ k t, 0 < t → t < 2*r+2 → okBound r H V k t)
    (w : W) (hw : w ∈ orbit (Weights.base r)) :
    signed (2*r+2) H X w ≤ coarse V w := by
  have hl (v : W) (hv : v ∈ orbit (Weights.base r)) : v.length = 2*r+2 := by
    have e := ((orbit_iff _ _).mp hv).length_eq
    simp [Weights.base] at e
    omega
  refine barrier _ _ (2*r+2) ?_ ?_ ?_ w hw
  · intro u hu v hv
    exact (orbit_iff _ _).mpr ((nb_perm _ _ hv).trans ((orbit_iff _ _).mp hu))
  · intro v hv
    have e := conservation v H X (hl v hv) (he v hv)
    push_cast at e ⊢
    convert e using 2; ring
  intro v hv
  have hm := nb_short v
  rw [nb_len,hl v hv] at hm
  have h1 : v.count 1 = r := by
    rw [((orbit_iff _ _).mp hv).count_eq]
    simp [Weights.base,List.count_replicate]
  have h2 : v.count 2 = 2 := by
    rw [((orbit_iff _ _).mp hv).count_eq]
    simp [Weights.base,List.count_replicate]
  rcases hok (invs v) (widthN v) (two_colors v (by omega) (by omega)) (by omega) with h|⟨x,y,h|h⟩
  · exact Or.inl ((cap_bound _ _ hx (hl v hv) (he v hv)).trans (Int.ofNat_le.mpr h))
  · right
    rw [rowActive,decide_eq_true_eq] at h
    exact Int.ofNat_lt.mp ((sum_control r x V y v h1 h2).trans_lt h)
  · have g := sum_control r x (fun _ _ => 0) y v h1 h2
    have lift : around (fun _ _ => 0) (invs v) (widthN v) = (fun _ => 0) := rfl
    rw [lift] at g
    omega

def grid (m H K : ℕ) (V : ℕ → ℕ) (k t : ℕ) : ℕ :=
  if t=0 ∨ m ≤ t then 0 else if K ≤ k then cap m H k t
  else V k / (2^112)^t % (2^112)

def basic (r H : ℕ) (V : ℕ → ℕ → ℕ) (k t : ℕ) (z : ℕ × ℤ) : Bool :=
  decide (t = 0 ∨ cap (2*r+2) H k t ≤ V k t) ||
  (if V k t = 1 then decide (envelope r z.1 z.2 (fun _ => 0) + (z.1:ℤ)*k + z.2*t < 0)
    else rowActive r H V k t z.1 z.2)

def group (r H : ℕ) (V : ℕ → ℕ → ℕ) (k : ℕ) (l : List (ℕ × ℤ)) : Bool :=
  l.length == 2*r+2 && ((List.range (2*r+2)).all fun t => basic r H V k t (l[t]?.getD (0,0)))

lemma by_group {r H k : ℕ} {V : ℕ → ℕ → ℕ} {l : List (ℕ × ℤ)}
    (h : group r H V k l = true) (t : ℕ) (ht : 0 < t) (hu : t < 2*r+2) :
    okBound r H V k t := by
  rw [group,Bool.and_eq_true] at h
  have e := List.all_eq_true.mp h.2 _ (List.mem_range.mpr hu)
  rw [basic,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with (e|e)|e
  · omega
  · exact Or.inl e
  right
  let z := l[t]?.getD (0,0)
  refine ⟨z.1,z.2,?_⟩
  split at e
  · exact Or.inr (of_decide_eq_true e)
  exact Or.inl e

def GridOK (r H : ℕ) (V : ℕ → ℕ → ℕ) (a b : ℕ) :=
  ∀ k, a ≤ k → k < b → ∀ t, 0 < t → t < 2*r+2 → okBound r H V k t

lemma GridOK.combine {r H a b c : ℕ} {V : ℕ → ℕ → ℕ}
    (u : GridOK r H V a b) (v : GridOK r H V b c) :
    GridOK r H V a c := by
  intro k hx hy
  by_cases hk : k < b
  · exact u _ hx hk
  exact v _ (by omega) hy

lemma GridOK.next {r H k : ℕ} {V : ℕ → ℕ → ℕ} {l : List (ℕ × ℤ)}
    (h : group r H V k l = true) : GridOK r H V k (k+1) := by
  intro j hx hy
  rw [show j=k by omega]
  exact by_group h

lemma GridOK.whole {r H K : ℕ} {V : ℕ → ℕ}
    (hf : GridOK r H (grid (2*r+2) H K V) 0 K) :
    ∀ k t, 0 < t → t < 2*r+2 → okBound r H (grid (2*r+2) H K V) k t := by
  intro k t ht hu
  by_cases h : k < K
  · exact hf k (by omega) h t ht hu
  left
  rw [grid,ite_eq_right (by omega),ite_eq_left (by omega)]

end Profile
end
end Kendall
