import Mathlib.Data.List.Range

-- L-collatz-two-clocks-0137-certificate
-- Two clocks as in Banthia, collatz-density-local, Challenge.lean.
-- https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Challenge.lean#L22-L43
namespace TwoClocks0137

noncomputable def chase (fuel : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun n e u => (n, e, u))
    (fun _ go n e u =>
      if n == 1 then (n, e, u)
      else if n % 2 == 0 then go (n / 2) (e + 1) u
      else go ((3 * n + 1) / 2) (e + 1) (u + 1)) fuel

def jump (r : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x119a00e88a0c2d80c2d80c2cf0a0f20a0ee0a0f20a0ec0a0ec08050080500a0e90a0e90601a080500e8030804c0804c0804c0c2a20601a0c29c0601a0c2950804a0804a0804a04008040080c2870601a0c27e0c27e08047080470a0d10804706017080470a0ce0a0ce04008040080a0ca0a0ca08043040080c2510c2510601606016080410601608040060160a0be0400704007040070a0bc0a0bc0803e040080e6680a0b60a0b60a0b60a0b3060140803b060140a0af0a0af0601406014060130601306013060140a0a70803808038080380a0a4020020e5b1020020c1df0a0a10a0a10a0a108035080350a09b020020e5570a0980a0980a0980c1bd060110803106011060100601006011060110802f0802f0802f060110a0890a08904005040050a086040050c18b040050802b0802c0802c0802c0600e0600e0a07d020020e4450c16c0a0790a0790a076080280c15e0802808026080260600d0600d0802508025040040600d0c13f0a06b0a06b0a06b0a067040040a065040040e37a0600b0600b0600b0600b0600b0a05e040040a05b0a05b0600a0600a0c1070600a0801d0600a0801c0801c02001020010c0f20c0f20a050020010a04c0a04c0801a0801a060080801a0a0470801a0c0ce060080600806008080160801606007020010c0b60c0b6080140801408013080140a038080140c0a10c0a10400204002080110801108011040020c0890600506005060050800e040020c079040020a0260800d0800d0800d06004060040800b040020c05b0800a0800a0800a0e0f2040010a01a04001080080800804001040010a0140a01406002040010800508005060020600208004060020a00a060020a00806001060010600108002080020800100000 (Nat.mul 20 r)) 1048576

def tail (r : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0xf2000f2002746027460162b0274600f200274600f2000f2000510005100223e0223e00510005100112300a1800a1800a1802e510051001d360051002e5100a1800a1800a180020b0020b01123005100182e0182e02949029490112302949007130294902441024410020b0020b00c1b00c1b00c1b0020b01f3901f39007130071300c1b007130040e0071302b4c00713007130071302b4c02b4c02b4c0020b00e1e02644026440264400e1e0040e00e1e0040e0213c0213c0040e0040e0091600916009160040e01c3400916009160091602d4f0010901021001090172c02847028470284700611006110233f001090122400b1900b1900b1901e370061100b19006110030c0030c006110061102a4a02a4a02a4a0061102542025420030c0030c00d1c0030c0203a0030c00d1c008140081400814008140081402c4d0000700f1f02745027450274500f1f0050f0223d0050f00a1700a170050f0050f00a1700a170020a0050f0182d029480294802948024400020a00c1a0020a01f38007120071200712007120071202b4b0020a02643026430040d0040d0213b0040d009150040d009150091500108001080284602846006100010800b1800b1800610006100030b0061002a4900610025410030b0030b0030b0081300813008130000602744027440050e0050e00a160050e00a160050e0294702947002090020900711007110071100209026420040c0040c0040c0091400107028450010700b170060f0060f0060f0030a0030a0081200005027430050d0050d0050d029460020800710002080040b0040b00106001060060e0060e00309000040050c0050c00207002070040a001050060d000030050b00206001040000200205000010000000000 (Nat.mul 20 r)) 1048576

noncomputable def sprint (fuel : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun n e u => chase 260 n e u)
    (fun _ go n e u =>
      if Nat.ble n 255 then
        if Nat.beq n 0 then go 0 (Nat.add e 8) u else
        let x := tail n
        (1, Nat.add e (Nat.mod x 256), Nat.add u (Nat.div x 256))
      else
        let a := jump (Nat.mod n 256)
        let d := Nat.div a 8192
        go (Nat.add (Nat.mul (Nat.pow 3 d) (Nat.div n 256)) (Nat.mod a 8192))
          (Nat.add e 8) (Nat.add u d)) fuel

abbrev Score := Bool × Nat × Nat × Nat

def joinScore (a b : Score) : Score :=
  (a.1 && b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def score (h u : Nat) (s : Nat × Nat × Nat) : Score :=
  let p := decide (s.2.1 + s.2.2 ≤ h)
  let q := decide (s.2.2 ≤ u)
  (s.1 == 1, p.toNat, q.toNat, (p && q).toNat)

noncomputable def batch (b h u lo len : Nat) : Score :=
  Nat.rec (motive := fun _ => Score) (true,0,0,0)
    (fun i prev => joinScore prev (score h u (sprint 30 (b + 32 * (lo + i)) 0 0))) len

def step (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

noncomputable def slow (fuel : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) fuel

-- Move the first step to the front, so evaluation can stop as soon as n = 1.
theorem slow_succ (k : Nat) (s : Nat × Nat × Nat) :
    slow (k+1) s = slow k (step s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem slow_one (k e u : Nat) : slow k (1,e,u) = (1,e,u) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (slow_succ k (1,e,u)).trans ih

theorem chase_eq (k n e u : Nat) : chase k n e u = slow k (n,e,u) := by
  induction k generalizing n e u with
  | zero => rfl
  | succ k ih =>
    rw [slow_succ]
    change (if n == 1 then (n,e,u) else if n % 2 == 0 then chase k (n/2) (e+1) u
      else chase k ((3*n+1)/2) (e+1) (u+1)) = slow k (step (n,e,u))
    by_cases hn : n = 1
    · subst n
      exact (slow_one k e u).symm
    · by_cases hp : n % 2 = 0 <;> simp [step, hn, hp, ih]


-- The low 8 bits determine every branch of the next eight steps above 255.
-- residue uses the unstopped map, including at 1.
def nextR (w : Nat × Nat) : Nat × Nat :=
  if w.1 % 2 = 0 then (w.1 / 2,w.2) else ((3*w.1+1)/2,w.2+1)

noncomputable def residue (k r : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (r,0) (fun _ a => nextR a) k

def liftR (q e u k : Nat) (a : Nat × Nat) : Nat × Nat × Nat :=
  (3^a.2 * q + a.1, e+k, u+a.2)

theorem next_lift (q e u k : Nat) (hq : 0 < q) (a : Nat × Nat) :
    step (liftR (2*q) e u k a) = liftR q e u (k+1) (nextR a) := by
  rcases a with ⟨r,c⟩
  have ht : 0 < 3^c * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hm : 3^c * (2*q) = 2 * (3^c * q) := Nat.mul_left_comm _ _ _
  have hp : 3^(c+1) * q = 3 * (3^c * q) := by
    rw [Nat.pow_succ, Nat.mul_comm (3^c) 3, Nat.mul_assoc]
  by_cases he : r % 2 = 0
  · have hn : 2 * (3^c * q) + r ≠ 1 := by omega
    have hpar : (2 * (3^c * q) + r) % 2 = 0 := by omega
    simp only [liftR, nextR, step, hm, hn, he, hpar, ite_false, ite_true, Nat.mul_add_div (by decide : 2 > 0), Prod.mk.injEq]
    simp [Nat.add_assoc]
  · have hn : 2 * (3^c * q) + r ≠ 1 := by omega
    have hpar : (2 * (3^c * q) + r) % 2 ≠ 0 := by omega
    simp only [liftR, nextR, step, hm, hn, he, hpar, ite_false, hp, Prod.mk.injEq]
    omega

theorem lift_eq (k q r e u : Nat) (hq : 0 < q) :
    slow k (2^k * q + r,e,u) = liftR q e u k (residue k r) := by
  induction k generalizing q with
  | zero => simp [slow, liftR, residue]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    change step (slow k (2^k * (2*q) + r,e,u)) = liftR q e u (k+1) (nextR (residue k r))
    rw [ih _ (by omega), next_lift _ _ _ _ hq]

theorem slow_add (a b : Nat) (s : Nat × Nat × Nat) :
    slow (a+b) s = slow b (slow a s) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

def offset (e u : Nat) (s : Nat × Nat × Nat) := (s.1,e+s.2.1,u+s.2.2)

theorem slow_offset (k n e u : Nat) :
    slow k (n,e,u) = offset e u (slow k (n,0,0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (slow k (n,e,u)) = offset e u (step (slow k (n,0,0)))
    rw [ih]
    generalize slow k (n,0,0) = t
    unfold step offset
    split <;> simp_all only [Nat.add_assoc]
    split <;> rfl

-- Each 20-bit entry stores the new residue and the number of odd steps.
-- The second table stores the two clocks for each positive small start.
noncomputable def tablesOK (r : Nat) : Bool :=
  decide (residue 8 r = (jump r % 8192, jump r / 8192)) &&
  ((r == 0) || decide (chase 260 r 0 0 = (1,tail r % 256,tail r / 256)))

set_option maxHeartbeats 50000000 in
theorem tables : (List.range 256).all tablesOK = true := by decide +kernel

theorem row (r : Nat) (hr : r < 256) :
    residue 8 r = (jump r % 8192, jump r / 8192) ∧
    (r = 0 ∨ chase 260 r 0 0 = (1,tail r % 256,tail r / 256)) := by
  have h := List.all_eq_true.mp tables r (List.mem_range.mpr hr)
  simpa [tablesOK] using h

theorem jump_eq (n e u : Nat) (hn : 255 < n) :
    slow 8 (n,e,u) =
      (3^(jump (n % 256) / 8192) * (n/256) + jump (n % 256) % 8192,e+8,u+jump (n % 256) / 8192) := by
  have h := lift_eq 8 (n/256) (n % 256) e u (by omega)
  rw [show 2^8 * (n/256) + n % 256 = n by omega, (row _ (Nat.mod_lt n (by decide : 0 < 256))).1] at h
  exact h

theorem tail_eq (k n e u : Nat) (hn : n < 256) (hp : n ≠ 0) :
    slow (260+k) (n,e,u) = (1,e+tail n % 256,u+tail n / 256) := by
  have ha := (row n hn).2.resolve_left hp
  rw [chase_eq 260] at ha
  rw [slow_add, slow_offset 260, ha]
  exact slow_one k _ _

theorem slow_zero (k e u : Nat) : slow k (0,e,u) = (0,e+k,u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (slow k (0,e,u)) = _
    rw [ih]
    simp [step, Nat.add_assoc]

theorem sprint_eq (j n e u : Nat) :
    sprint j n e u = slow (260 + j*8) (n,e,u) := by
  induction j generalizing n e u with
  | zero => exact chase_eq 260 n e u
  | succ j ih =>
    change (if Nat.ble n 255 then
      if Nat.beq n 0 then sprint j 0 (e+8) u else
      (1,e+tail n % 256,u+tail n / 256)
      else sprint j (3^(jump (n % 256) / 8192) * (n/256) + jump (n % 256) % 8192)
        (e+8) (u+jump (n % 256) / 8192)) = _
    by_cases hn : n ≤ 255
    · rw [ite_eq_left (by simpa using hn : Nat.ble n 255 = true)]
      by_cases hp : n = 0
      · subst n
        rw [ite_eq_left (by decide : Nat.beq 0 0 = true), ih,
          show 260 + (j+1)*8 = 8 + (260 + j*8) by omega, slow_add 8, slow_zero 8]
      · rw [ite_eq_right (by simpa using hp : ¬ Nat.beq n 0 = true)]
        exact (tail_eq _ n e u (by omega) hp).symm
    · rw [ite_eq_right (by simpa using hn : ¬ Nat.ble n 255 = true), ih,
        show 260 + (j+1)*8 = 8 + (260 + j*8) by omega, slow_add 8, jump_eq n e u (by omega)]

theorem sprint500 (n e u : Nat) : sprint 30 n e u = slow 500 (n,e,u) :=
  sprint_eq 30 n e u

def tally (w : Nat → Nat × Nat × Nat) (h u n : Nat) : Score :=
  let p := fun i => decide ((w i).2.1 + (w i).2.2 ≤ h)
  let q := fun i => decide ((w i).2.2 ≤ u)
  let xs := List.range n
  (xs.all (fun i => (w i).1 == 1), (xs.filter p).length, (xs.filter q).length,
    (xs.filter (fun i => p i && q i)).length)

theorem filter_succ (p : Nat → Bool) (n : Nat) :
    ((List.range (n+1)).filter p).length = ((List.range n).filter p).length + (p n).toNat := by
  cases hp : p n <;> simp [List.range_succ, List.filter_append, hp]

theorem tally_succ (w : Nat → Nat × Nat × Nat) (h u n : Nat) :
    tally w h u (n+1) = joinScore (tally w h u n) (score h u (w n)) := by
  simp only [tally, filter_succ, joinScore, score]
  simp [List.range_succ]

noncomputable def orbit (b i : Nat) := slow 500 (b + 32*i,0,0)

theorem extend (b h u lo len : Nat) :
    tally (orbit b) h u (lo+len) =
      joinScore (tally (orbit b) h u lo) (batch b h u lo len) := by
  induction len with
  | zero =>
    change _ = joinScore _ (true,0,0,0)
    simp [joinScore]
  | succ k ih =>
    rw [← Nat.add_assoc, tally_succ, ih]
    change _ = joinScore _ (joinScore (batch b h u lo k)
      (score h u (sprint 30 (b + 32 * (lo + k)) 0 0)))
    rw [sprint500]
    simp only [orbit, joinScore, Bool.and_assoc, Nat.add_assoc]

theorem advance {b h u lo len : Nat} {a c : Score}
    (ha : tally (orbit b) h u lo = a) (hc : batch b h u lo len = c) :
    tally (orbit b) h u (lo+len) = joinScore a c := by
  rw [extend, ha, hc]

theorem conclude (w : Nat → Nat × Nat × Nat) {h u n x y z : Nat}
    (check : tally w h u n = (true,x,y,z)) :
    let p := fun i => decide ((w i).2.1 + (w i).2.2 ≤ h)
    let q := fun i => decide ((w i).2.2 ≤ u)
    let xs := List.range n
    (∀ i : Nat, i < n → (w i).1 = 1) ∧ (xs.filter p).length = x ∧
      (xs.filter q).length = y ∧ (xs.filter (fun i => p i && q i)).length = z := by
  simpa only [tally, Prod.mk.injEq, List.all_eq_true, List.mem_range, beq_iff_eq] using check

-- Compare the transition functions before instantiating the recursion at 500.
theorem bridge (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : f = step)
    {b h u n x y z : Nat} (check : tally (orbit b) h u n = (true,x,y,z)) :
    let run := fun fuel m : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat)
      (m, 0, 0) (fun _ s => f s) fuel
    let w := fun i : Nat => run 500 (b + 32*i)
    tally w h u n = (true,x,y,z) := by
  have aux (k : Nat) :
      (fun i : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat)
        (b + 32*i, 0, 0) (fun _ s => f s) k) = (fun i => slow k (b + 32*i,0,0)) := by
    subst f
    rfl
  exact (congrArg (fun w => tally w h u n) (aux 500)).trans check

set_option maxHeartbeats 100000000 in
theorem block0 : batch 262163 126 36 0 256 = (true, 149, 108, 108) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block1 : batch 262163 126 36 256 256 = (true, 127, 90, 90) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block2 : batch 262163 126 36 512 256 = (true, 123, 95, 95) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block3 : batch 262163 126 36 768 256 = (true, 105, 101, 101) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block4 : batch 262163 126 36 1024 256 = (true, 129, 98, 98) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block5 : batch 262163 126 36 1280 256 = (true, 117, 106, 106) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block6 : batch 262163 126 36 1536 256 = (true, 120, 111, 111) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block7 : batch 262163 126 36 1792 256 = (true, 119, 95, 95) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block8 : batch 262163 126 36 2048 256 = (true, 125, 88, 88) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block9 : batch 262163 126 36 2304 256 = (true, 123, 115, 115) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block10 : batch 262163 126 36 2560 256 = (true, 98, 96, 96) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block11 : batch 262163 126 36 2816 256 = (true, 158, 103, 103) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block12 : batch 262163 126 36 3072 256 = (true, 109, 86, 86) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block13 : batch 262163 126 36 3328 256 = (true, 108, 78, 78) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block14 : batch 262163 126 36 3584 256 = (true, 121, 109, 109) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block15 : batch 262163 126 36 3840 256 = (true, 83, 80, 80) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block16 : batch 262163 126 36 4096 256 = (true, 125, 98, 98) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block17 : batch 262163 126 36 4352 256 = (true, 132, 122, 122) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block18 : batch 262163 126 36 4608 256 = (true, 97, 95, 95) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block19 : batch 262163 126 36 4864 256 = (true, 113, 106, 106) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block20 : batch 262163 126 36 5120 256 = (true, 135, 108, 108) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block21 : batch 262163 126 36 5376 256 = (true, 108, 76, 76) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block22 : batch 262163 126 36 5632 256 = (true, 131, 107, 107) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block23 : batch 262163 126 36 5888 256 = (true, 127, 122, 122) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block24 : batch 262163 126 36 6144 256 = (true, 111, 103, 103) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block25 : batch 262163 126 36 6400 256 = (true, 129, 106, 106) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block26 : batch 262163 126 36 6656 256 = (true, 154, 106, 106) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block27 : batch 262163 126 36 6912 256 = (true, 119, 97, 97) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block28 : batch 262163 126 36 7168 256 = (true, 108, 69, 69) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block29 : batch 262163 126 36 7424 256 = (true, 129, 118, 118) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block30 : batch 262163 126 36 7680 256 = (true, 121, 116, 116) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block31 : batch 262163 126 36 7936 256 = (true, 82, 78, 78) := by
  decide +kernel

theorem totals : tally (orbit 262163) 126 36 8192 = (true,3835,3186,3186) := by
  have acc0 : tally (orbit 262163) 126 36 0 = (true,0,0,0) := rfl
  have acc1 := advance acc0 block0
  have acc2 := advance acc1 block1
  have acc3 := advance acc2 block2
  have acc4 := advance acc3 block3
  have acc5 := advance acc4 block4
  have acc6 := advance acc5 block5
  have acc7 := advance acc6 block6
  have acc8 := advance acc7 block7
  have acc9 := advance acc8 block8
  have acc10 := advance acc9 block9
  have acc11 := advance acc10 block10
  have acc12 := advance acc11 block11
  have acc13 := advance acc12 block12
  have acc14 := advance acc13 block13
  have acc15 := advance acc14 block14
  have acc16 := advance acc15 block15
  have acc17 := advance acc16 block16
  have acc18 := advance acc17 block17
  have acc19 := advance acc18 block18
  have acc20 := advance acc19 block19
  have acc21 := advance acc20 block20
  have acc22 := advance acc21 block21
  have acc23 := advance acc22 block22
  have acc24 := advance acc23 block23
  have acc25 := advance acc24 block24
  have acc26 := advance acc25 block25
  have acc27 := advance acc26 block26
  have acc28 := advance acc27 block27
  have acc29 := advance acc28 block28
  have acc30 := advance acc29 block29
  have acc31 := advance acc30 block30
  have acc32 := advance acc31 block31
  exact acc32

end TwoClocks0137

theorem Conjectures.Collatz.TwoClocks0137Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (262163+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 126); let u := fun i : Nat => decide ((w i).2.2 ≤ 36); let xs := List.range 8192; (∀ i : Nat, i < 8192 → (w i).1 = 1) ∧ (xs.filter h).length = 3835 ∧ (xs.filter u).length = 3186 ∧ (xs.filter (fun i => h i && u i)).length = 3186) := by
  intro step run w h u xs
  have checked := TwoClocks0137.bridge step rfl TwoClocks0137.totals
  exact TwoClocks0137.conclude w checked
