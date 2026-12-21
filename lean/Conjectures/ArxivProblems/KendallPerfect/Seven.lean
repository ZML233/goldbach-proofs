import Conjectures.ArxivProblems.KendallPerfect.SevenTables
open Equiv Function Finset
namespace Kendall
noncomputable section
variable {n : ℕ}
lemma digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (22*i)) % 2^22 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.and_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_and]

lemma digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (22*i)) % 2^22 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.or_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_or]

lemma full_digit (x i : ℕ) : digit x i &&& 4194303 = digit x i := by
  change digit x i &&& (2^22 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

lemma digit_right (x i k : ℕ) :
    digit (x / 4194304^k) i = digit x (k+i) := by
  rw [digit,digit,pow_add,Nat.div_div_eq_div_mul]

lemma digit_left (x i k : ℕ) :
    digit (x * 4194304^k) (i+k) = digit x i := by
  rw [digit,digit,add_comm i,pow_add,mul_comm x,Nat.mul_div_mul_left _ _
    (Nat.pow_pos (by decide))]

def stripe : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 4194304 * stripe k

lemma stripe_ok (k : ℕ) : 4194303 * stripe k + 1 = 4194304^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stripe,pow_succ,←ih]; ring

lemma rep_eq : rep = stripe 4096 := by
  unfold rep
  rw [←stripe_ok,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

lemma stripe_digits (r : ℕ) (hr : r < 4194304) (k i : ℕ) :
    digit (r * stripe k) i ≤ r := by
  induction k generalizing i with
  | zero => simp [stripe,digit]
  | succ k ih =>
    rw [stripe,show r*(1+4194304*stripe k)=r+4194304*(r*stripe k) by ring]
    cases i with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    | succ i =>
      rw [add_comm i 1,←digit_right,pow_one,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr,zero_add]
      exact ih _

lemma capped {x r : ℕ} (h : bounded x r = true) (hr : r < 4194304) (i : ℕ) :
    digit x i ≤ r := by
  rw [bounded,beq_iff_eq,rep_eq] at h
  rw [←h,digit_and]
  exact Nat.and_le_right.trans (stripe_digits _ hr _ _)

lemma digit_add (x y : ℕ) (h : ∀ i, digit x i + digit y i < 4194304) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  have e (j : ℕ) : (x+y)/4194304^j = x/4194304^j + y/4194304^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul x,
        ←Nat.div_div_eq_div_mul y,ih]
      have g := h j
      unfold digit at g
      omega
  unfold digit
  rw [e]
  have g := h i
  unfold digit at g
  omega

theorem digit_sum (l : List ℕ) (r : ℕ)
    (h : ∀ x ∈ l, ∀ i, digit x i ≤ r) (hL : l.length*r < 4194304) (i : ℕ) :
    digit l.sum i = (l.map (fun x => digit x i)).sum ∧ digit l.sum i ≤ l.length*r := by
  induction l generalizing i with
  | nil => simp [digit]
  | cons a l ih =>
    rw [List.length_cons,add_mul,one_mul] at hL ⊢
    have ha := h a List.mem_cons_self
    have g (j : ℕ) := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) j
    have e (j : ℕ) : digit a j + digit l.sum j < 4194304 := by
      have := ha j
      have := (g j).2
      omega
    rw [List.sum_cons,digit_add _ _ e,List.map_cons,List.sum_cons]
    have := ha i
    have := g i
    omega

lemma digit_mul (x r n : ℕ) (h : ∀ i, digit x i ≤ r) (g : n*r < 4194304) (i : ℕ) :
    digit (n*x) i = n*digit x i := by
  have hh := digit_sum (List.replicate n x) r (fun y hy => by
    rw [(List.mem_replicate.mp hy).2]; exact h) (by simpa using g) i
  simpa [List.map_replicate] using hh.1
lemma exch_end (i : ℕ) (w : W) (h : w.length ≤ i+1) : exch i w = w := by
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · rfl
    · rfl
    simp at h
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      rw [exch,ih]
      simpa using h

theorem on_binary (hc : allBase = true) (i v : ℕ) (b : W) (hb : b ∈ BList) :
    digit (shuffle i v) (indexB b) = digit v (indexB (exch i b)) := by
  by_cases hi : i < 11
  · have h := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) b hb
    simp only [baseCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨h0,h1⟩,h2⟩,e⟩ := h
    simp only [shuffle,ite_eq_left hi,digit_or,digit_and,h0,h1,h2]
    have pp : 0 < 2^i := Nat.pow_pos (by decide)
    rcases e with (e|e)|e
    · rw [ite_eq_left e,ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [Nat.and_zero,Nat.or_zero,full_digit,e]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left e]
      rw [Nat.and_zero,Nat.and_zero,Nat.zero_or,Nat.zero_or,full_digit,digit_right,e,add_comm (2^i)]
    · rw [ite_eq_right (by omega),ite_eq_left e,ite_eq_right (by omega)]
      rw [Nat.and_zero,Nat.and_zero,Nat.zero_or,Nat.or_zero,full_digit,←e,digit_left]
  have hl := ((rows_mem _ _ _ _ _).mp hb).1
  rw [shuffle,ite_eq_right hi,exch_end i b (by omega)]
lemma split_exch (i : ℕ) (w : W) :
    skel (exch i w) = exch i (skel w) ∧ body (exch i w) = exch (dest i (skel w)) (body w) ∨
    skel (exch i w) = exch i (skel w) ∧ body (exch i w) = body w ∧ 12 ≤ dest i (skel w) := by
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · right
      fin_cases a <;> exact ⟨rfl,rfl,le_rfl⟩
    fin_cases a <;> fin_cases b <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl,le_rfl⟩
  | succ i ih =>
    cases w with
    | nil => exact Or.inr ⟨rfl,rfl,le_rfl⟩
    | cons a w =>
      rcases ih w with ⟨e,f⟩|⟨e,f,g⟩
      · left
        fin_cases a <;> simp [exch,skel,body,dest] at e f ⊢ <;> simp [e,f]
      right
      fin_cases a <;> simp [exch,skel,body,dest] at e f g ⊢ <;> simp [e,f] <;> omega

def Fpack (X : W → ℕ) (w : W) : ℕ := digit (X (skel w)) (indexB (body w))

lemma epack (X : W → ℕ) (hc : allBase = true) (i : ℕ) (w : W) (h : body w ∈ BList) :
    digit (shuffle (dest i (skel w)) (X (exch i (skel w)))) (indexB (body w)) =
      Fpack X (exch i w) := by
  rw [Fpack,on_binary hc _ _ _ h]
  rcases split_exch i w with ⟨e,f⟩|⟨e,f,g⟩
  · rw [e,f]
  have hl := ((rows_mem _ _ _ _ _).mp h).1
  rw [e,f,exch_end (dest i (skel w)) (body w) (by omega)]

lemma Fpack_row (X : W → ℕ) (hc : allBase = true) (w : W) (hb : body w ∈ BList)
    (h : check7 X (skel w) = true) : points (Fpack X) w 13 % 343 = 0 := by
  let s := skel w
  let l := X s :: ((List.range 13).map fun i => shuffle (dest i s) (X (exch i s)))
  let q := quotient7 (near X s)
  simp only [check7,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have he : 343*q = l.sum := h3
  have hL : ∀ x ∈ l, ∀ i, digit x i ≤ 511 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact capped h1 (by decide)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact capped (h4 i hi) (by decide)
  have e := (digit_sum l 511 hL (by simp [l]) (indexB (body w))).1
  rw [←he,digit_mul _ 31 _ (capped h2 (by decide)) (by decide)] at e
  simp only [l,s,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,epack X hc _ w hb] at e
  exact Nat.mod_eq_zero_of_dvd ⟨_,e.symm⟩
def tag7 := List.ofFn (tag (n:=13) 7)
def split7 (w : W) := (skel w,body w)

lemma split7_mem (w : W) (h : w ∈ orbit tag7) :
    skel w ∈ MList ∧ body w ∈ BList := by
  have p := (orbit_iff _ _).mp h
  have h1 : (skel w).Perm (skel tag7) := p.map _
  have h2 : (body w).Perm (body tag7) := p.filter _
  exact ⟨(orbit_iff _ _).mpr h1,(orbit_iff _ _).mpr h2⟩

lemma split7_inj : Injective split7 := by
  intro v w h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  clear h
  induction v generalizing w with
  | nil =>
    cases w
    · rfl
    · simp [skel] at e
  | cons a v ih =>
    cases w with
    | nil => simp [skel] at e
    | cons b w =>
      fin_cases a <;> fin_cases b <;>
        simp [skel,body] at e f ⊢ <;> exact ih e f

def tally : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c => if a+b+c=0 then 1 else 0
  | n+1,a,b,c =>
      (if a=0 then 0 else tally n (a-1) b c) +
      (if b=0 then 0 else tally n a (b-1) c) +
      (if c=0 then 0 else tally n a b (c-1))

lemma size_rows (n a b c : ℕ) : (rows n a b c).length = tally n a b c := by
  induction n generalizing a b c with
  | zero => rw [rows,tally]; split <;> rfl
  | succ n ih => simp only [rows,tally,List.length_append,color,apply_ite List.length,
      List.length_nil,List.length_map,ih]

lemma split7_perm : ((orbit tag7).map split7).Perm (MList ×ˢ BList) := by
  apply List.Subperm.perm_of_length_le
  · apply List.Nodup.subperm ((rows_nd _ _ _ _).map split7_inj)
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact List.mem_product.mpr (split7_mem _ hw)
  rw [List.length_map,List.length_product,orbit,MList,BList,size_rows,size_rows,size_rows]
  decide +kernel

lemma sum_prod (l k : List W) (f : W × W → ℕ) :
    ((l ×ˢ k).map f).sum =
      (l.map fun a => (k.map (fun b => f (a,b))).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      ih,List.map_cons,List.sum_cons]

lemma digit_left_small (x i k : ℕ) (h : i < k) : digit (x * 4194304^k) i = 0 := by
  have e : k = (i+1)+(k-(i+1)) := by omega
  conv_lhs => rw [e,pow_add,pow_succ,mul_comm (4194304^i)]
  rw [show x * (4194304 * 4194304 ^ i * 4194304 ^ (k-(i+1))) =
    (x * 4194304 ^ (k-(i+1)) * 4194304) * 4194304^i by ring]
  conv_lhs => arg 2; rw [←zero_add i]
  rw [digit_left]
  simp [digit]

lemma shifted_bound (x k : ℕ) (hx : ∀ i, digit x i ≤ 511) (i : ℕ) :
    digit (x*4194304^k) i ≤ 511 := by
  by_cases h : i < k
  · rw [digit_left_small _ _ _ h]; decide
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [e,add_comm k,digit_left]
  exact hx _

def weightMask := (BList.map fun b => 4194304^(4096-indexB b)).sum

lemma hash_sound (x : ℕ) (hx : bounded x 511 = true)
    (le : ∀ b ∈ BList, indexB b ≤ 4096) :
    digit (x*weightMask) 4096 = (BList.map fun b => digit x (indexB b)).sum := by
  let z := BList.map (fun b => x*4194304^(4096-indexB b))
  have hz (y : ℕ) (hy : y ∈ z) (i : ℕ) : digit y i ≤ 511 := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact shifted_bound _ _ (capped hx (by decide)) _
  have hs : z.length*511 < 4194304 := by
    simp only [z,List.length_map,BList,size_rows]
    decide +kernel
  rw [weightMask,←List.sum_map_mul_left,(digit_sum z 511 hz hs _).1]
  simp only [z,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b h
  simpa only [Nat.add_sub_of_le (le b h)] using digit_left x (indexB b) (4096-indexB b)
theorem reduce7 (X : W → ℕ) (h0 : allBase = true)
    (h1 : MList.all (check7 X) = true)
    (h2 : (MList.map (fun s => digit (X s*weightMask) 4096)).sum % 343 = 245) :
    good 13 (7^3) (Fpack X) tag7 = true := by
  have h3 : BList.all (fun b => indexB b ≤ 4096) = true := by decide +kernel
  have hle : ∀ b ∈ BList, indexB b ≤ 4096 := by simpa [List.all_eq_true] using h3
  rw [good,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
  constructor
  · intro w hw
    obtain ⟨hs,hb⟩ := split7_mem w hw
    rw [beq_iff_eq]
    exact Fpack_row X h0 _ hb (List.all_eq_true.mp h1 _ hs)
  let f (z : W × W) := digit (X z.1) (indexB z.2)
  have e := (split7_perm.map f).sum_eq
  rw [List.map_map,sum_prod] at e
  change (List.map (f ∘ split7) (orbit tag7)).sum % 343 ≠ 0
  rw [e]
  have e' : (MList.map fun a => (BList.map (fun b => f (a,b))).sum) =
      MList.map (fun s => digit (X s*weightMask) 4096) := by
    apply List.map_congr_left
    intro a ha
    have h := List.all_eq_true.mp h1 a ha
    simp only [check7,Bool.and_eq_true] at h
    exact (hash_sound _ h.1.1.1 hle).symm
  rw [e',h2]
  decide
theorem base_sound : allBase = true := by decide +kernel

theorem fourteen {C : Finset (G 13)} (hc : Cover C) : False := by
  apply by_residue hc (p:=7) rfl (by decide) (by decide) (Fpack tab7) 3
  apply reduce7 tab7 base_sound
  · decide +kernel
  · decide +kernel

end
end Kendall
