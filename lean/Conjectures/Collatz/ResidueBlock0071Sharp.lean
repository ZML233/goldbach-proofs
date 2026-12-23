import Mathlib
import Conjectures.Collatz.TwoClocks0019Certificate
namespace CollatzBlocks

open CollatzClock

def path (k : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun n => (n,0)) (fun _ f r =>
    if r % 2 = 0 then f (r/2)
    else let p := f ((3*r+1)/2); (p.1,p.2+1)) k

/-- The quotient stays positive through a k-bit block. Consequently none
of the k steps can encounter the absorbing state before it is applied. -/
theorem lift (k r q a b : ℕ) (hq : 0 < q) :
    fast k (r+2^k*q,a,b) =
      ((path k r).1 + 3^(path k r).2*q, a+k, b+(path k r).2) := by
  induction k generalizing r q a b with
  | zero => simp [path,fast]
  | succ k ih =>
    have hq' : 0 < 2^k*q := by positivity
    have hp : 2^(k+1)*q = 2*(2^k*q) := by ring
    have hn : r+2^(k+1)*q ≠ 1 := by omega
    have he : (r+2^(k+1)*q) % 2 = r % 2 := by omega
    rw [fast_step]
    have pr : path (k+1) r = if r % 2 = 0 then path k (r/2) else
      ((path k ((3*r+1)/2)).1,(path k ((3*r+1)/2)).2+1) := rfl
    rw [pr]
    simp only [step, if_neg hn, he]
    split
    · rw [show (r+2^(k+1)*q)/2 = r/2 + 2^k*q by omega, ih _ _ _ _ hq]
      rw [show a+1+k = a+(k+1) by omega]
    · have e : (3 * (r+2^(k+1)*q)+1)/2 = (3*r+1)/2 + 2^k*(3*q) := by
        rw [show 2^k*(3*q) = 3*(2^k*q) by ring]; omega
      rw [e,ih _ _ _ _ (by omega : 0 < 3*q)]
      simp only [pow_succ,Nat.mul_assoc]
      rw [show a+1+k = a+(k+1) by omega, show b+1+(path k ((3*r+1)/2)).2 = b+((path k ((3*r+1)/2)).2+1) by omega]

theorem chain (s : State) (k m : ℕ) :
    fast (k+m) s = fast k (fast m s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,fast_step,ih,fast_step]



/- Each entry stores a pair of small natural numbers. Both tables are
checked against their defining recurrences below, including the stopping check. -/
private def jumps : ℕ := 0x6682088a70b6182d860b3d80f2503b940f2503b140ec501410050403a540e950068c0504200dc04c40131004c40a89801a30a71801a30a55804a40129004a40020800820a1d801a309f9827e6011d00474034540474005cc0474033940ce5002080082032940ca5010d000820945825160058c016301050016301010016302f940072001c8007202f140bc500f90008219a1c0b6502d940b6502cd4014300ed0014302bd40af50050c0143004cc0133004cc0143029d4038400e10038402914002116c5c0021077d80a15028540a1500d500354026d40021155dc098502614098506f58011300c5001130040c01030044c011300bd002f400bd00113022540895001480052021940052062d8005200ad002c400b1002c40038c00e301f5400211115c16c601e54079501d9402840579802840099002640034c00d30095002540010800d304fd806b501ad406b5019d400420195400420de9c00b3002cc00b3002cc00b3017940042016d405b50028c00a3041d800a30075000a30071001c400044001103c980f260141400110131404c50069001a40020c01a4011d401a40339800830020c0083005900164001cc001102d980b66005100144004d0014400e140144028580a160008800220045001140045000220225800530014c005300390002201e5800220099400d40035000d40010c0043002d00022016d800a40029000a403c9c00120069400120021000840004800120051401450008c00120015000540008c00230011000230029400230021400130004c0013000900024000500000

private def tails : ℕ := 0x403d00f8c9e327565a327403e327403d00f20148057c89f2220148054644c0a3028c0aa2b88056c74805a2b8c0a3028c0a160858246448055c6171892a64a946464a9261e4a982920a416085823630d8c3630582727dc9f261c98736309871c1098798ac987261c98798ae62b98ac5823c3a226889a2263c387043c387047885e211c107042c24b092c247046870b092c24b099eb44814240481585e3a88ea23a822188867e8c4814848c8b322cc8b6e78886322c886180c603221888694aa52a94a88868496125180c603383460374806033834a082820a082820a089ab03803e3e2a78a9e2a73e3c7857a887852e28b8a1e147852e28b8a14087855a6242990a642980905023430502707c907241c907241c90796ac502869a1a61a1068476846842a246842a24a8910044018ca23282018401302cc0b2018806160c80692a88068294583160c58326209882620300889e2271c147052c287052c287058ea63a91208482221c887221c4828498604181060428243818aa03812e2c7861e18786140c5032420280869c6851a146858ca4402201c40216105840c043011c18706120c20018146050e0838214102811a18180161430208041000a080800000000

def jump (r : ℕ) : ℕ × ℕ :=
  let v := (jumps >>> (18*r)) % 262144
  (v/16,v % 16)

def tail (r : ℕ) : ℕ × ℕ :=
  let v := (tails >>> (14*r)) % 16384
  (v/128,v % 128)

theorem jump_ok : ∀ i < 256, jump i = path 8 i := by decide +kernel

theorem tail_ok : ∀ i < 256, 0 < i →
    fast 100 (i,0,0) = (1,(tail i).1,(tail i).2) := by decide +kernel



def offset (a b : ℕ) (s : State) : State :=
  (s.1,a+s.2.1,b+s.2.2)

theorem commute (a b k : ℕ) (s : State) :
    fast k (offset a b s) = offset a b (fast k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [fast_step,fast_step,←ih]
    congr 1
    by_cases h : s.1 = 1 <;> by_cases e : s.1 % 2 = 0 <;>
      simp [step,offset,h,e,Nat.add_assoc]

def small (s : State) : State :=
  (1, s.2.1 + (tail s.1).1, s.2.2 + (tail s.1).2)

theorem small_eq (k : ℕ) (s : State) (h : s.1 < 256) (hp : 0 < s.1) :
    fast (100+k) s = small s := by
  obtain ⟨n,a,b⟩ := s
  have ht := commute a b 100 (n,0,0)
  rw [tail_ok n h hp] at ht
  change fast 100 (n,a,b) = small (n,a,b) at ht
  rw [Nat.add_comm,chain,ht,fast_one _ _ rfl]

def advance (s : State) : State :=
  let p := jump (s.1 % 256)
  (p.1 + 3^p.2*(s.1/256),s.2.1+8,s.2.2+p.2)

theorem advance_eq (s : State) (h : 256 ≤ s.1) : fast 8 s = advance s := by
  obtain ⟨n,a,b⟩ := s
  change 256 ≤ n at h
  have e := lift 8 (n % 256) (n / 256) a b (by omega)
  rw [show n % 256 + 2^8 * (n/256) = n from Nat.mod_add_div n 256,
      ← jump_ok _ (Nat.mod_lt n (by decide : 0 < 256))] at e
  exact e

def speed (blocks : ℕ) : State → State :=
  Nat.rec (motive := fun _ => State → State) (fast 100) (fun i k s =>
    if s.1 < 256 then
      if 0 < s.1 then small s else fast (100+(i+1)*8) s
    else k (advance s)) blocks

theorem speed_eq (blocks : ℕ) (s : State) :
    speed blocks s = fast (100+blocks*8) s := by
  induction blocks generalizing s with
  | zero => rfl
  | succ i ih =>
    change (if s.1 < 256 then
      if 0 < s.1 then small s else fast (100+(i+1)*8) s
      else speed i (advance s)) = _
    split
    · split
      · exact (small_eq _ _ (by assumption) (by assumption)).symm
      · rfl
    · next h =>
        rw [ih,Nat.succ_mul,← Nat.add_assoc,chain s,advance_eq _ (by omega)]

def eval (n : ℕ) : State := speed 50 (n,0,0)

theorem eval_eq (n : ℕ) : eval n = run 500 n := by
  rw [eval,speed_eq,fast_run]



def good (x a b M n : ℕ) : Prop :=
  let s := eval n
  s.1 = 1 ∧ s.2.1 ≤ M ∧
    2 ^ s.2.1 * (3 ^ b * x) ≤ 2 ^ a * (3 ^ s.2.2 * n)

instance (x a b M n : ℕ) : Decidable (good x a b M n) := by
  unfold good
  infer_instance

def covers (x a b M base len : ℕ) : Prop :=
  ∀ i < len, good x a b M (base+i)

instance (x a b M base len : ℕ) : Decidable (covers x a b M base len) := by
  unfold covers
  infer_instance

theorem merge (x a b M base l k : ℕ)
    (left : covers x a b M base l)
    (right : covers x a b M (base+l) k) :
    covers x a b M base (l+k) := by
  intro i hi
  by_cases hl : i < l
  · exact left i hl
  · have h := right (i-l) (by omega)
    rwa [show base+l+(i-l)=base+i by omega] at h

private theorem bridge (fuel x a b y M base top : ℕ)
    (hx : run fuel x = (1,a,b)) (hy : (run fuel y).2.1 = M)
    (hall : ∀ n, base ≤ n → n ≤ top → (run fuel n).1 = 1 ∧ (run fuel n).2.1 ≤ M ∧
       2 ^ (run fuel n).2.1 * (3 ^ b * x) ≤ 2 ^ a * (3 ^ (run fuel n).2.2 * n)) :
    let step := fun s : Nat × Nat × Nat =>
      if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
      else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun n : Nat =>
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    run x = (1,a,b) ∧ (run y).2.1 = M ∧
     ∀ n, base ≤ n → n ≤ top → (run n).1 = 1 ∧ (run n).2.1 ≤ M ∧
       2 ^ (run n).2.1 * (3 ^ b * x) ≤ 2 ^ a * (3 ^ (run n).2.2 * n) := by
  exact ⟨hx,hy,hall⟩

theorem certify (x a b y M base top len : ℕ)
    (bounds : top+1 = base+len)
    (hx : eval x = (1,a,b)) (hy : (eval y).2.1 = M)
    (all : covers x a b M base len) :
    let step := fun s : Nat × Nat × Nat =>
      if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
      else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun n : Nat =>
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
    run x = (1,a,b) ∧ (run y).2.1 = M ∧
     ∀ n, base ≤ n → n ≤ top → (run n).1 = 1 ∧ (run n).2.1 ≤ M ∧
       2 ^ (run n).2.1 * (3 ^ b * x) ≤ 2 ^ a * (3 ^ (run n).2.2 * n) := by
  rw [eval_eq] at hx hy
  refine bridge 500 x a b y M base top hx hy ?_
  intro n hn ht
  have h := all (n-base) (by omega)
  rw [Nat.add_sub_of_le hn] at h
  unfold good at h
  rw [eval_eq] at h
  exact h



/-- The recursive Boolean certificate has depth k for an interval of length 2^k. -/
def tree (x a b M k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun n => decide (good x a b M n))
    (fun i t n => t n && t (n + 2^i)) k

theorem tree_covers (x a b M k base : ℕ)
    (h : tree x a b M k base = true) : covers x a b M base (2^k) := by
  induction k generalizing base with
  | zero =>
    change decide (good x a b M base) = true at h
    intro i hi
    rw [show i = 0 by simpa using hi,Nat.add_zero]
    exact of_decide_eq_true h
  | succ k ih =>
    change (tree x a b M k base && tree x a b M k (base+2^k)) = true at h
    rw [pow_succ,Nat.mul_two]
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    exact merge _ _ _ _ _ _ _ (ih _ hl) (ih _ hr)

end CollatzBlocks

theorem Conjectures.Collatz.ResidueBlock0071Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 293330 = (1, 112, 59) ∧ (run 293198).2.1 = 226 ∧
        (∀ n : Nat, 290817 ≤ n → n ≤ 294912 → (run n).1 = 1 ∧ (run n).2.1 ≤ 226 ∧ 2 ^ (run n).2.1 * (3 ^ 59 * 293330) ≤ 2 ^ 112 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 293330 112 59 293198 226 290817 294912 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 293330 112 59 226 12 290817 (by decide +kernel))
