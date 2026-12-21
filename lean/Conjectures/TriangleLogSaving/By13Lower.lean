import Mathlib

/- Fixed parity masks for Buyi's 16814 instance, Unified Outline §§7.2–7.3 and 12.3.
   Independent lower bound. No upper-bound certificate is imported.
   Three-point tests force three pairwise crossing cuts on an even relation.
   A positive vector balances all three cuts. The remaining linear readings
   must then have full column rank. -/

noncomputable section
open Finset
open scoped Classical
namespace By13LowerMasks

abbrev Bit := ZMod 2
def sg (b : Bit) : ℝ := if b = 0 then 1 else -1
lemma opposite {b c : Bit} (h : b ≠ c) : sg b = -sg c := by
  have bits : ∀ r : Bit, r = 0 ∨ r = 1 := by decide
  rcases bits b with rfl|rfl <;> rcases bits c with rfl|rfl <;>
    first | contradiction | simp [sg]
lemma other : ∀ a b c : Bit, b ≠ a → c ≠ a → b = c := by decide
lemma mate : ∀ a : Bit, ∃ b : Bit, b ≠ a := by decide

variable {D J : Type} [Fintype D] [Fintype J]
def measurement (a : D → Bit) : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ x, sg (a x) * w x
  map_add' w v := by simp [mul_add, sum_add_distrib]
  map_smul' r w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

def legal (w : D → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ 3 ≤ (univ.filter fun x => 0 < w x).card
def recovers (a : J → D → Bit) : Prop :=
  ∀ w v : D → ℝ, legal w → legal v →
    (∀ j, (measurement (a j) w)^2 = (measurement (a j) v)^2) → w = v
def pt (x : D) : D → ℝ := fun y => if y = x then 1 else 0
lemma read_pt (a : D → Bit) (x : D) : measurement a (pt x) = sg (a x) := by
  change (∑ y, sg (a y) * (if y = x then (1:ℝ) else 0)) = _
  simp [mul_ite]
lemma triple_legal {x y z : D} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    legal (r • pt x + s • pt y + pt z) := by
  constructor
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt]
    split_ifs <;> linarith
  · have hc : ({x,y,z} : Finset D).card = 3 := by simp [xy,xz,yz]
    rw [← hc]
    apply card_le_card
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;>
      simp [pt,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz,hr,hs]
lemma separates {a : J → D → Bit} (R : recovers a)
    {x y z : D} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ j, a j x ≠ a j y ∧ a j x ≠ a j z := by
  by_contra! hn
  have e := R _ _ (triple_legal xy xz yz (r:=1) (s:=3) (by norm_num) (by norm_num))
    (triple_legal xy xz yz (r:=2) (s:=2) (by norm_num) (by norm_num)) (by
      intro j
      simp only [map_add,map_smul,read_pt,smul_eq_mul]
      by_cases h : a j x = a j y
      · rw [h]; ring
      · rw [opposite (Ne.symm h), ← hn j h]; ring)
  have h := congrFun e x
  norm_num [pt,xy,xz] at h

def cross (a b : D → Bit) : Prop := ∀ r s, ∃ x, a x = r ∧ b x = s
omit [Fintype D] in
lemma cross_ne {a b : D → Bit} (h : cross a b) : a ≠ b := by
  rintro rfl
  obtain ⟨x,hx,hx'⟩ := h 0 1
  exact zero_ne_one (hx.symm.trans hx')
omit [Fintype J] in
lemma support {k : ℕ} (h : k+1 < Fintype.card D) (u : Fin k → D → Bit)
    (L : J → Finset (Fin k)) :
    ∃ S : Finset D, S.Nonempty ∧
      ∀ x ∈ S, ∀ j : J, ∃ y ∈ S, y ≠ x ∧ (∑ i ∈ L j, u i y) = ∑ i ∈ L j, u i x := by
  let T : (D → Bit) →ₗ[Bit] (Option (Fin k) → Bit) :=
    { toFun := fun w i => ∑ x, w x * (i.elim 1 (fun r => u r x))
      map_add' := by intro w v; ext i; simp [add_mul,sum_add_distrib]
      map_smul' := by intro r w; ext i; simp [mul_sum,mul_assoc] }
  have hh : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_pi,Fintype.card_option,Fintype.card_fin]; exact h)
  obtain ⟨w,hw,hw0⟩ := (Submodule.ne_bot_iff _).mp hh
  have tw : T w = 0 := hw
  let S := univ.filter fun x => w x ≠ 0
  refine ⟨S, ?_, ?_⟩
  · by_contra hn
    exact hw0 (funext fun x => by
      by_contra h0
      exact hn ⟨x,mem_filter.mpr ⟨mem_univ _,h0⟩⟩)
  intro x hx j
  let b := fun y => ∑ i ∈ L j, u i y
  have w0 : ∑ y, w y = 0 := by simpa [T] using congrFun tw none
  have wi (i : Fin k) : ∑ y, w y * u i y = 0 := by simpa [T] using congrFun tw (some i)
  have zero : (∑ y, w y * (1 + b x + b y)) = 0 := by
    simp only [mul_add, mul_one, sum_add_distrib]
    rw [w0, ← sum_mul, w0, zero_mul, zero_add, zero_add]
    simp only [b, mul_sum]
    rw [sum_comm]
    simp [wi]
  by_contra! hn
  have diag : ∀ c : Bit, 1 + c + c = 1 := by decide
  have off : ∀ c d : Bit, d ≠ c → 1 + c + d = 0 := by decide
  rw [sum_eq_single x] at zero
  · rw [diag, mul_one] at zero
    exact (mem_filter.mp hx).2 zero
  · intro y _ hy
    by_cases h0 : w y = 0
    · rw [h0,zero_mul]
    · have neq : b y ≠ b x := hn y (mem_filter.mpr ⟨mem_univ _,h0⟩) hy
      rw [off _ _ neq,mul_zero]
  · simp

def side (S : Finset D) (a : D → Bit) (r : Bit) := S.filter fun x => a x = r
omit [Fintype D] in
lemma in_side {S : Finset D} {a : D → Bit} {r : Bit} {x : D} :
    x ∈ side S a r ↔ x ∈ S ∧ a x = r := mem_filter

omit [Fintype D] in
lemma cross_min {S : Finset D} {a b : D → Bit} {r : Bit} {x y : D}
    (hx : x ∈ side S a r) (hy : y ∈ side S a r) (hne : b x ≠ b y)
    (hmin : ∀ t, (side S b t).Nonempty → (side S a r).card ≤ (side S b t).card) :
    cross a b := by
  intro u t
  obtain ⟨z,hz,hzt⟩ : ∃ z ∈ side S a r, b z = t := by
    by_cases e : b x = t
    · exact ⟨x,hx,e⟩
    · exact ⟨y,hy,other _ _ _ hne.symm (Ne.symm e)⟩
  by_cases e : u = r
  · exact ⟨z,(in_side.mp hz).2.trans e.symm,hzt⟩
  by_contra! hn
  have sub : side S b t ⊆ side S a r := by
    intro w hw
    obtain ⟨hws,hwt⟩ := in_side.mp hw
    exact in_side.mpr ⟨hws,other _ _ _ (fun h => hn w h hwt) (Ne.symm e)⟩
  have eq := eq_of_subset_of_card_le sub (hmin t ⟨z,in_side.mpr ⟨(in_side.mp hz).1,hzt⟩⟩)
  rw [← eq] at hx hy
  exact hne ((in_side.mp hx).2.trans (in_side.mp hy).2.symm)

lemma sep_pair {a : J → D → Bit} (R : recovers a) (d : 3 ≤ Fintype.card D)
    {x y : D} (xy : x ≠ y) : ∃ j, a j x ≠ a j y := by
  obtain ⟨z,hz,zy⟩ := exists_mem_ne (s := univ.erase x)
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega) y
  obtain ⟨j,hj,_⟩ := separates R xy (mem_erase.mp hz).1.symm zy.symm
  exact ⟨j,hj⟩

lemma triangle {a : J → D → Bit} (R : recovers a) (d : 3 ≤ Fintype.card D)
    (S : Finset D) (hS : S.Nonempty)
    (rep : ∀ x ∈ S, ∀ j : J, ∃ y ∈ S, y ≠ x ∧ a j y = a j x) :
    ∃ i j k, cross (a i) (a j) ∧ cross (a i) (a k) ∧ cross (a j) (a k) := by
  obtain ⟨x₀,h₀⟩ := hS
  obtain ⟨y₀,_,hxy⟩ := exists_mem_ne (s := univ) (by rw [card_univ]; omega) x₀
  obtain ⟨i₀,_⟩ := sep_pair R d hxy
  let P := univ.filter fun p : J × Bit => (side S (a p.1) p.2).Nonempty
  obtain ⟨⟨i,r⟩,hi,mi⟩ := P.exists_min_image (fun p => (side S (a p.1) p.2).card)
    ⟨(i₀,a i₀ x₀),mem_filter.mpr ⟨mem_univ _,x₀,in_side.mpr ⟨h₀,rfl⟩⟩⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  have xs := (in_side.mp hx).1
  obtain ⟨y,ys,yx,hyi⟩ := rep x xs i
  have hy : y ∈ side S (a i) r := in_side.mpr ⟨ys,hyi.trans (in_side.mp hx).2⟩
  have cr (j : J) (hj : a j x ≠ a j y) : cross (a i) (a j) :=
    cross_min hx hy hj (fun t ht => mi (j,t) (mem_filter.mpr ⟨mem_univ _,ht⟩))
  let U := univ.filter fun j => a j x ≠ a j y
  obtain ⟨j₀,hj₀⟩ := sep_pair R d yx.symm
  obtain ⟨j,hj,mj⟩ := U.exists_min_image (fun t => (side S (a t) (a t x)).card)
    ⟨j₀,mem_filter.mpr ⟨mem_univ _,hj₀⟩⟩
  have jxy : a j x ≠ a j y := (mem_filter.mp hj).2
  obtain ⟨z,zs,zx,jzx⟩ := rep x xs j
  have yz : y ≠ z := fun h => jxy (jzx.symm.trans (congrArg (a j) h.symm))
  obtain ⟨k,kxy,kxz⟩ := separates R yx.symm zx.symm yz
  refine ⟨i,j,k,cr j jxy,cr k kxy,?_⟩
  intro u v
  by_cases e : a j x = u
  · by_cases f : a k x = v
    · exact ⟨x,e,f⟩
    · exact ⟨z,jzx.trans e,other _ _ _ kxz.symm (Ne.symm f)⟩
  by_cases f : a k x = v
  · by_contra! hn
    have sub : side S (a k) (a k x) ⊆ side S (a j) (a j x) := by
      intro w hw
      obtain ⟨ws,wk⟩ := in_side.mp hw
      exact in_side.mpr ⟨ws,other _ _ _ (fun h => hn w h (wk.trans f)) e⟩
    have eq := eq_of_subset_of_card_le sub (mj k (mem_filter.mpr ⟨mem_univ _,kxy⟩))
    have hz : z ∈ side S (a j) (a j x) := in_side.mpr ⟨zs,jzx⟩
    rw [← eq] at hz
    exact kxz (in_side.mp hz).2.symm
  · exact ⟨y,other _ _ _ jxy.symm (Ne.symm e),other _ _ _ kxy.symm (Ne.symm f)⟩

lemma balance_at {a b c : D → Bit} (ab : cross a b) (ac : cross a c) (bc : cross b c)
    (x : D) : ∃ w : D → ℝ, (∀ y, 0 ≤ w y) ∧ 0 < w x ∧
      measurement a w = 0 ∧ measurement b w = 0 ∧ measurement c w = 0 := by
  have nn (i y : D) : 0 ≤ pt i y := by unfold pt; split <;> norm_num
  have pos : 0 < pt x x := by simp [pt]
  by_cases h : ∃ y, a y ≠ a x ∧ b y ≠ b x ∧ c y ≠ c x
  · obtain ⟨y,ha,hb,hc⟩ := h
    have posXY := add_pos_of_pos_of_nonneg pos (nn y x)
    refine ⟨pt x + pt y,fun t => add_nonneg (nn x t) (nn y t),posXY,?_,?_,?_⟩ <;>
      simp only [map_add,read_pt,opposite ha,opposite hb,opposite hc,add_neg_cancel]
  obtain ⟨u,hu⟩ := mate (a x)
  obtain ⟨v,hv⟩ := mate (b x)
  obtain ⟨r,hr⟩ := mate (c x)
  obtain ⟨i,ai,bi⟩ := ab u v
  obtain ⟨j,aj,cj⟩ := ac u r
  obtain ⟨k,bk,ck⟩ := bc v r
  have ci : c i = c x := by
    by_contra e
    exact h ⟨i,ai ▸ hu,bi ▸ hv,e⟩
  have bj : b j = b x := by
    by_contra e
    exact h ⟨j,aj ▸ hu,e,cj ▸ hr⟩
  have ak : a k = a x := by
    by_contra e
    exact h ⟨k,e,bk ▸ hv,ck ▸ hr⟩
  have rest (t : D) := add_nonneg (nn i t) (add_nonneg (nn j t) (nn k t))
  have posFour := add_pos_of_pos_of_nonneg pos (rest x)
  refine ⟨pt x + (pt i + (pt j + pt k)),fun t => add_nonneg (nn x t) (rest t),
    posFour,?_,?_,?_⟩ <;> simp only [map_add,read_pt,ai,bi,aj,cj,bk,ck,ci,bj,ak,
      opposite hu,opposite hv,opposite hr] <;> ring

lemma balance {a b c : D → Bit} (ab : cross a b) (ac : cross a c) (bc : cross b c) :
    ∃ w : D → ℝ, (∀ y, 0 < w y) ∧
      measurement a w = 0 ∧ measurement b w = 0 ∧ measurement c w = 0 := by
  choose w hw using balance_at ab ac bc
  refine ⟨∑ x, w x,?_,?_,?_,?_⟩
  · intro y
    let ev : (D → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj y
    change 0 < ev (∑ x, w x)
    rw [map_sum]
    exact sum_pos' (fun x _ => (hw x).1 y) ⟨y,mem_univ _,(hw y).2.1⟩
  · rw [map_sum]; exact sum_eq_zero (fun x _ => (hw x).2.2.1)
  · rw [map_sum]; exact sum_eq_zero (fun x _ => (hw x).2.2.2.1)
  · rw [map_sum]; exact sum_eq_zero (fun x _ => (hw x).2.2.2.2)

lemma all_legal (d : 3 ≤ Fintype.card D) (w : D → ℝ) (h : ∀ x, 0 < w x) : legal w := by
  refine ⟨fun x => (h x).le,?_⟩
  rw [filter_true_of_mem (fun x _ => h x),card_univ]
  exact d

lemma obstruction {a : J → D → Bit} (R : recovers a) (d : 3 ≤ Fintype.card D)
    {i j k : J} (ij : cross (a i) (a j)) (ik : cross (a i) (a k))
    (jk : cross (a j) (a k)) : Fintype.card D + 3 ≤ Fintype.card J := by
  have hij : i ≠ j := fun e => cross_ne ij (congrArg a e)
  have hik : i ≠ k := fun e => cross_ne ik (congrArg a e)
  have hjk : j ≠ k := fun e => cross_ne jk (congrArg a e)
  let E : Finset J := {i,j,k}
  have ec : E.card = 3 := by simp [E,hij,hik,hjk]
  by_contra! h
  let T : (D → ℝ) →ₗ[ℝ] (↥(Eᶜ) → ℝ) :=
    LinearMap.pi fun l : ↥(Eᶜ) => measurement (a l.val)
  have hh : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,card_compl,ec]; omega)
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff _).mp hh
  have tv : T v = 0 := hv
  obtain ⟨w,hw,wi,wj,wk⟩ := balance ij ik jk
  let s := fun x => (|v x|+1) / w x
  obtain ⟨p,_,hp⟩ := univ.exists_max_image s (by
    rw [← card_pos,card_univ];omega)
  let M := s p
  have big (x : D) : |v x|+1 ≤ M*w x := (div_le_iff₀ (hw x)).mp (hp x (mem_univ _))
  have ep : legal (M • w + v) := by
    apply all_legal d
    intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [big x,neg_le_abs (v x)]
  have em : legal (M • w - v) := by
    apply all_legal d
    intro x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [big x,le_abs_self (v x)]
  have eq := R _ _ ep em (by
    intro l
    rw [map_add,map_sub,map_smul,smul_eq_mul]
    by_cases e : l ∈ E
    · have z : measurement (a l) w = 0 := by
        simp only [E,mem_insert,mem_singleton] at e
        rcases e with rfl|rfl|rfl <;> assumption
      rw [z]; ring
    · have z : measurement (a l) v = 0 := congrFun tv ⟨l,mem_compl.mpr e⟩
      rw [z]; ring)
  apply hv0
  ext x
  have hx := congrFun eq x
  simp only [Pi.add_apply,Pi.sub_apply] at hx
  change v x = 0
  linarith

/-- A lower bound for fixed binary parity masks on the nonnegative domain
with at least three positive entries. -/
theorem lower {k : ℕ} (d : 3 ≤ Fintype.card D) (h : k+1 < Fintype.card D)
    (u : Fin k → D → Bit) (L : J → Finset (Fin k))
    (R : recovers (fun j x => ∑ i ∈ L j, u i x)) :
    Fintype.card D + 3 ≤ Fintype.card J := by
  obtain ⟨S,hS,rep⟩ := support h u L
  obtain ⟨_,_,_,ij,ik,jk⟩ := triangle R d S hS rep
  exact obstruction R d ij ik jk
end By13LowerMasks
end

noncomputable section
open Finset
namespace By13LowerInstance

def Q := (range 16814).filter fun q =>
  16814 < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (16814-q) ∧ Odd (16814-q)

def listed : List ℕ :=
  [8461, 8521, 8527, 8581, 8623, 8647, 8713, 8761, 8803, 8821,
   8863, 8887, 8941, 9091, 9127, 9133, 9241, 9277, 9337, 9397,
   9403, 9421, 9463, 9601, 9787, 9817, 9907, 9931, 9973, 10111,
   10141, 10177, 10243, 10267, 10333, 10453, 10477, 10513, 10567, 10597,
   10651, 10663, 10723, 10771, 10861, 10891, 10957, 10987, 10993, 11071,
   11113, 11131, 11161, 11173, 11251, 11257, 11287, 11311, 11383, 11467,
   11491, 11587, 11617, 11701, 11821, 11827, 11863, 11953, 12157, 12163,
   12211, 12253, 12301, 12373, 12391, 12451, 12457, 12487, 12517, 12541,
   12553, 12583, 12613, 12637, 12703, 12721, 12757, 12763, 12907, 12967,
   13171, 13177, 13183, 13267, 13297, 13381, 13441, 13513, 13597, 13627,
   13633, 13693, 13963, 14011, 14083, 14107, 14143, 14197, 14221, 14293,
   14341, 14347, 14431, 14437, 14503, 14533, 14563, 14593, 14653, 14683,
   14731, 14797, 14821, 14827, 14947, 14983, 15013, 15031, 15061, 15073,
   15091, 15121, 15187, 15193, 15217, 15271, 15331, 15361, 15391, 15493,
   15511, 15583, 15601, 15643, 15661, 15727, 15817, 15823, 15877, 15907,
   15937, 15991, 16057, 16063, 16087, 16141, 16183, 16267, 16273, 16381,
   16417, 16447, 16477, 16573, 16603, 16633, 16651, 16657, 16741, 16747,
   16811]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma distinct : listed.Nodup := by decide +kernel

def test (q : ℕ) : Bool :=
  q < 16814 && 16814 < 2*q && q % 2 == 1 && (16814-q) % 2 == 1 &&
  2 ≤ q && Nat.minFac q == q && 2 ≤ 16814-q && Nat.minFac (16814-q) == 16814-q
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma listed_valid : listed.all test = true := by decide +kernel

lemma count : 171 ≤ Q.card := by
  have listed_card : listed.toFinset.card = 171 := by
    rw [List.toFinset_card_of_nodup distinct]; rfl
  rw [← listed_card]
  apply card_le_card
  intro q h
  have ok := List.all_eq_true.mp listed_valid q (List.mem_toFinset.mp h)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := ok
  exact mem_filter.mpr ⟨mem_range.mpr h₁,h₂,Nat.prime_def_minFac.mpr ⟨h₅,h₆⟩,
    Nat.odd_iff.mpr h₃,Nat.prime_def_minFac.mpr ⟨h₇,h₈⟩,Nat.odd_iff.mpr h₄⟩

end By13LowerInstance
end

noncomputable section
open Finset
namespace By13LowerInstance
open scoped Classical
open By13LowerMasks
def bit (q j : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
section
def good (w : ℕ → ℝ) := (∀ q ∈ Q, 0 ≤ w q) ∧ 3 ≤ (Q.filter fun q => 0 < w q).card
def readSq (V : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ q ∈ Q, (if Even (∑ j ∈ V, bit q j) then w q else -w q))^2
def works (H : Finset (Finset ℕ)) :=
  ∀ w v : ℕ → ℝ, good w → good v → (∀ V ∈ H, readSq V w = readSq V v) →
    ∀ q ∈ Q, w q = v q
def feasible (m : ℕ) : Prop :=
  ∃ H ∈ ((range 166).powerset).powersetCard m, works H

abbrev D := ↥Q
def extW (w : D → ℝ) (q : ℕ) := if h : q ∈ Q then w ⟨q,h⟩ else 0
lemma at_q (w : D → ℝ) (q : D) : extW w q.val = w q := by simp [extW,q.property]
lemma isgood (w : D → ℝ) (hw : legal w) : good (extW w) := by
  refine ⟨fun q hq => ?_,hw.2.trans ?_⟩
  · simpa only [extW,dite_eq_left hq] using hw.1 ⟨q,hq⟩
  · apply card_le_card_of_injOn (fun q : D => q.val)
    · intro q hq
      refine mem_filter.mpr ⟨q.property,?_⟩
      rw [at_q]
      exact (mem_filter.mp hq).2
    · exact Subtype.val_injective.injOn

def indices (V : Finset ℕ) := univ.filter fun i : Fin 166 => i.val ∈ V
def labels (i : Fin 166) (x : D) : Bit := bit x.val i.val

lemma parity {V : Finset ℕ} (h : V ⊆ range 166) (x : D) :
    (∑ i ∈ indices V, labels i x) = ((∑ j ∈ V, bit x.val j : ℕ) : Bit) := by
  rw [Nat.cast_sum]
  refine sum_bij (fun (i : Fin 166) _ => i.val) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨⟨j,mem_range.mp (h hj)⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

lemma measurement_eval {E : Type} [Fintype E] (a : E → Bit) (w : E → ℝ) :
    measurement a w = ∑ x, sg (a x) * w x := rfl

lemma sameRead {V : Finset ℕ} (h : V ⊆ range 166) (w : D → ℝ) :
    readSq V (extW w) =
    (measurement (fun x => ∑ i ∈ indices V, labels i x) w)^2 := by
  unfold readSq
  rw [sum_subtype Q (p := fun q => q ∈ Q) (fun _ => Iff.rfl)]
  apply congrArg (fun r : ℝ => r^2)
  rw [measurement_eval]
  apply sum_congr rfl
  intro q _
  simp only [at_q,sg,parity h,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]
  split <;> simp

theorem necessary {m : ℕ} (hm : feasible m) : 174 ≤ m := by
  obtain ⟨H,hH,recovery⟩ := hm
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hH
  have inc (V : ↥H) := mem_powerset.mp (sub V.property)
  let L := fun V : ↥H => indices V.val
  have R : recovers (fun j x => ∑ i ∈ L j, labels i x) := by
    intro w v hw hv he
    have eq := recovery _ _ (isgood w hw) (isgood v hv) (by
      intro V hV
      have e := inc ⟨V,hV⟩
      rw [sameRead e,sameRead e]
      exact he ⟨V,hV⟩)
    funext x
    simpa only [at_q] using eq x.val x.property
  have c : 171 ≤ Fintype.card D := by rw [Fintype.card_coe]; exact count
  have l := By13LowerMasks.lower (by omega) (by omega) labels L R
  have eqH : Fintype.card (↥H) = m := (Fintype.card_coe H).trans hc
  rw [eqH] at l
  omega

end
end By13LowerInstance
end

theorem Conjectures.TriangleLogSaving.By13Lower : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let Q := rows 16814
let good := fun w : ℕ → ℝ => (∀ q ∈ Q, 0 ≤ w q) ∧ 3 ≤ (Q.filter fun q => 0 < w q).card
let readSq := fun (V : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ q ∈ Q, (if Even (∑ j ∈ V, bit q j) then w q else -w q))^2
∀ H : Finset (Finset ℕ), H ⊆ (Finset.range 166).powerset →
  (∀ w v : ℕ → ℝ, good w → good v → (∀ V ∈ H, readSq V w = readSq V v) →
    ∀ q ∈ Q, w q = v q) → 174 ≤ H.card) := by
  intro rows bit Q good readSq H hH h
  exact By13LowerInstance.necessary (m := H.card)
    ⟨H, Finset.mem_powersetCard.mpr ⟨hH, rfl⟩, h⟩
