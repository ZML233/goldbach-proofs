import Mathlib.Init

-- Ordinary stopping times follow Ya-Ping Lu (OEIS A153330) and SatoriYoukai,
-- collatz-step-differences-lean4 at d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Adapted from zyz-poet, AdjacentWindows0016Certificate at d8d84d349162785cc0e5f4a080f3b78196ed1077,
-- and csz-2301, AdjacentWindows0008Certificate at 975de98224de5e144e700b8411871e16a119d9c7
-- in goldbach-proofs (Apache-2.0). New window, time table and general peak comparison.
namespace Adjacent0020

def step (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def run (t n : Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) t

def H (n : Nat) : Nat := (run 500 n).2.1 + (run 500 n).2.2

-- At 1 both clocks stop, so padding the computation preserves the whole state.
theorem stopped (n t : Nat) (hit : (run t n).1 = 1) (k : Nat) :
    run (t + k) n = run t n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (run (t + k) n) = run t n
    rw [ih, step, ite_eq_left hit]

def valid (f : Nat → Nat) (i : Nat) : Bool :=
  let s := run 182 (40961 + i)
  s.1 == 1 && (s.2.1 + s.2.2 == f i)

def block (f : Nat → Nat) (q : Nat) : Bool :=
  (List.range 64).all (fun r => valid f (64 * q + r))

set_option maxRecDepth 16384 in
theorem lookup (f : Nat → Nat) (blocks : ∀ q < 32, block f q = true)
    (last : valid f 2048 = true) (i : Nat) (hi : i ≤ 2048) :
    (run 500 (40961 + i)).1 = 1 ∧ H (40961 + i) = f i := by
  have h : valid f i = true := by
    by_cases edge : i = 2048
    · exact edge.symm ▸ last
    have hb := blocks (i / 64) (by omega)
    unfold block at hb
    have hr := List.all_eq_true.mp hb (i % 64) (List.mem_range.mpr (by omega))
    rwa [Nat.div_add_mod] at hr
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  unfold H
  rw [show run 500 (40961 + i) = run 182 (40961 + i) from stopped _ _ h.1 318]
  exact h

-- A checked table on a closed interval supplies both ends of each adjacent pair.
-- The three consecutive entries starting at p witness the two sharp bounds.
theorem compareTimes (start width p bound ties : Nat) (arrival : Nat → Prop)
    (clock f : Nat → Nat) (hp : p + 2 ≤ width)
    (get : ∀ i ≤ width, arrival (start + i) ∧ clock (start + i) = f i)
    (bounds : (List.range width).all (fun i =>
        decide (f (i+1) ≤ f i + bound) && decide (f i ≤ f (i+1) + bound)) = true)
    (drop : f (p+1) = f (p+2) + bound) (rise : f (p+1) = f p + bound)
    (count : ((List.range width).filter (fun i => f i == f (i+1))).length = ties) :
    (∀ n : Nat, start ≤ n → n ≤ start + width - 1 → arrival n ∧ arrival (n+1) ∧
      clock (n+1) ≤ clock n + bound ∧ clock n ≤ clock (n+1) + bound) ∧
    clock (start + (p+1)) = clock (start + (p+2)) + bound ∧
    clock (start + (p+1)) = clock (start + p) + bound ∧
    ((List.range width).filter (fun i => clock (start+i) == clock (start+i+1))).length = ties := by
  rw [List.all_eq_true] at bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn htop
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have left := get i (by omega)
    have right := get (i + 1) (by omega)
    have pair := bounds i (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pair
    rw [← Nat.add_assoc] at right
    refine ⟨left.1, right.1, ?_⟩
    rwa [left.2, right.2]
  · rwa [(get (p+1) (by omega)).2, (get (p+2) hp).2]
  · rwa [(get (p+1) (by omega)).2, (get p (by omega)).2]
  · have eq : (List.range width).filter (fun i => clock (start+i) == clock (start+i+1)) =
        (List.range width).filter (fun i => f i == f (i+1)) := by
      apply List.filter_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [(get i (by omega)).2, Nat.add_assoc, (get (i+1) (by omega)).2]
    exact (congrArg List.length eq).trans count

-- Entry i occupies nine bits starting at bit 9 * i, with H 40961 first.
def height (i : Nat) : Nat :=
  let packed : Nat := 0x650928d84c261308ca6532994ca6532b09846532994ca6532b08ca843296072391c994ca5832a11088442195084b42194ca6532a592c4b32b09844b2592c963125960964b258c4624b32960b0582c1609658258c4624b2592c964b258c46231188c4969625a586231188c4623125b08ca6532a8c6231188c46231188e47239188c4624b25a58963125994ca6532994ca962592c96c261225846561309841f0fb09841f0fb0984c2611943e310fb083e1f0f87c3e310f8c4626532994ca3132994ca4b25bb9dc3125960b031188c4623918a586231188e4723125b0984c2610c584c2613098431188c4623118b08623118b08626518a8d84c261309843918a58964b259a8ee6a3ba8d46773b994caa33ba592ca351a594658518c52c964b0c4629625ad4ca6532994623918a11083118994ca9618b08ca65329612c4b4b12c72391ca592c654b0c46231188c46231188c462964b0c462314b40200391c96072311c8c472391c92c96314b160b0582c160625818960b031188e47239189952c964b384ee653bb0984c26130984c23b99472391cb8472c21c8e472391c8e472391c994ca391c96072c21c960b0582c0e472963bb852c964b160b0962c160b0582c0e472392c194ca653299472651ca8c72391c8e472c21c994ca391cb0872c21cb0984391c8e472391c994ca391c8e472651ca5872391c994ca651c8f87c391c99472651ca592c391c8e472391cb8472391c8e472c21ca592c964b0e472961c8f872391c8f8723e1c8f87c391ca592c391ca592c391c8e472ee1c8e472391c8e472e13ba592c6532994ca3932994ca391c8e472391c9a8ca6532c0072501c9aa01008007c3e6a1cb0984964b1952c964b1a8d41f0fb85c2650fa592c6532a58ca6532a583e1f0f9a8d4960fb8472391ca112c654b385c2964b194ca654b0e4d46a352103e840fa1072391c8e472840fa1146a351960ca39328e47265328e47239328e4726532a10ca84328e50884420e4726a0f940a0964b2592c844b1dcee391ca592c391c9a908844225872961c9412c964b2592c6a1c9a8d4391c8e4726a1c9a8d4773ba1108843ba1108391c8e472501c9a872391ca592c6a3ba110850281a8a06a28211086a352592c9635384d46a350e4d4e1350e472391c8e47239350f87c3e1f1dcd43e350e4726a350f87c39350e472391c9a8731f1cad472391c9a8d46a3b940a05028140a06a281a8d4964b1a8d4964b3852c964b1412c6a4b140d46a350e472e14b140a06a35140d49635140a0391c940a0501c8b058964b1412c504b0b12c964b0b0582c1c9416ab55a94072501c960b0391cb0984c21cad584c2610b072b51cb08a05028140a0581c9a984c261140582c160b0582c161a8d46a16309842c16140585816140582c160b058581cb84b0582c1a984776130984c2612d56a39612d56ab55aad472b51ca58d46a351a8d4b51cb85c26a35258d46a3507c3e391c960b0b51c960b0b55a87d6a585a9dc3e1f0f960b0581c8e472582c0e4b0392c1dcee1f0fa592c960f9a92c964b2d43e840fa112c964b07c3e580fa110884422d43e6a0fa11081f0fa592c840f960b084422590858421dd2c964b1dcee773b960b0582c160b0842c160b06a350e4726a35160b0582c160d458350e472391ca592cb535174ba391c9a872961c960b0964b160b0584b28d46582c1a8b0582c1612c964b160b0584b211088442258d49635160b06a351a8d46a35160b0582c1612c6f4b160b0582c160b06a4b2d4b0582c160b06a2c1a8d4582c160b0582c0f87c1f0fa103eb50fad50884422d56a894b160b0844221109004221108b55a8e472b55aa592c964b0e56a965aa5872391c8e472585a8e472391ca1072391ca592c1f0f960b0580fa592c582c160b06a2c224b0582c28d46390fc02003e1f0f87c961f0f87c391c8f87c3e1c8f87c3e1f0f872b51cad4d46a351a8d4581ca24b0582c22472581c960b0391c8e472961ca592c964b0e52c964b1612c964b2592c960fa24b0582c28cb0582c2592c582c2592c6a2c400de6f37c00d45835160582c161a8d48935225128944a25122c44a25126a35225128935225122c16224588916224582c162592c6a352d60100801bcd496352592c6a352592c96352d52c964b2583f000fad4b0582c2d56ab50fad4de6f37a256a965aa592cb55aa592c965aad56a964b2592cb54b2592c964b2592c960fb84b0582c3512cd44b2592c964b385c2964b160b0582c1612c584b1bd2c964b2592c6f4b160b06a3512cd45835160b0964b12c964b4b12c96582c160b0392c0e4b0582c160b0584b12c964b258b0966f25960b06a35385c2e135161c2e1708b0d48935160b0582c0b0585835160b0582c0f8585816160b02c16160b02c160f87c2c161605858161dcb0582c160b0580fa592c964b25872961ca8d46391c8f87c2c1cad4ee773b9dc5877160f8ee773b8b05839160f87c773b8f8ee773bad56a2c161dcee39160f87c391ca5872961c8f8d46a352592c9616384ee773b8f92c964b0f87c964b2592c964b225128944960d47c351612c964b2592c58352d4b0582c1dc72961ca592c391c8e472391ca592c391cad472b51ca592c964b2592c393522512b55aa256aa35aad56a391cad56a391c9dd50a8541dc72771c9dc72391c8e472b51ca592c391ca5872961ca592c6a350f87c773528d46773ba58ee963ba8d2c964b2592c96351dcee964b2592ca34b2d56a964b2d56ab54b1603e1f0f9dd2c5d4b160b0582c160b0584b258b0582c3503ed40fb51a81f0fa2512960fb51a8964b2592cc24b1752c964b30984c235174ba5d2eb50ba5d2e8f87c964b0f87c964b1607c3e1f2592ca84b0f872391c87c3e774b160b0773b9dcee3e3ba592c1f0f8e472390f960b03e1f1dc7c391f1607c3e1f160b0580fa392c964b2d472b51ca391c391c960b0581ca24b0582c0f83ea80f92d1289448e472a80fa392c964b22472961c8e472391c92c964b1c92c96391ca2472d41ca252c964b2592c890fad47c3e1f0f92cb54b2592c964b2592c394b3512c964b23872961c8f9128944a2512b51cb51a8391ca38723e1c8f87c391cad56a961c8f87c964b0e52c774b3cc72391cad56ab51cad56a964b0f92c3e4b1dcee391c8f87c3e1c9dd2c964b0f8726a1cad47c3e1f2592c3e1caa0582c161612c6a4b0b058964b2d56a2c4b2d56a2c162d458b5162d56ab55aad56ab5
  (packed >>> (9 * i)) % 512

-- Each kernel check covers 64 inputs. The extra neighbor is checked separately.
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
theorem blocks : ∀ q < 32, block height q = true := by
  iterate 32
    refine Nat.forall_lt_succ_right.mpr ⟨?_, by decide +kernel⟩
  intro q hq
  omega

-- Instantiate the arithmetic before applying it to a recursive clock.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem window (arrival : Nat → Prop) (clock : Nat → Nat)
    (get : ∀ i ≤ 2048, arrival (40961 + i) ∧ clock (40961 + i) = height i) :
    (∀ n : Nat, 40961 ≤ n → n ≤ 43008 → arrival n ∧ arrival (n+1) ∧
      clock (n+1) ≤ clock n + 230 ∧ clock n ≤ clock (n+1) + 230) ∧
    clock 42249 = clock 42250 + 230 ∧ clock 42249 = clock 42248 + 230 ∧
    ((List.range 2048).filter (fun i => clock (40961+i) == clock (40961+i+1))).length = 933 := by
  refine compareTimes 40961 2048 1287 230 933 arrival clock height (by decide) get ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Adjacent0020

open Adjacent0020

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem Conjectures.Collatz.AdjacentWindows0020Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 230; (∀ n : Nat, 40961 ≤ n → n ≤ 43008 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 42249 = H 42250 + 230 ∧ H 42249 = H 42248 + 230 ∧ ((List.range 2048).filter (fun i => H (40961+i) == H (40961+i+1))).length = 933) := by
  intro step run clock A
  -- Identify the recursors before projecting a symbolic 500-step run.
  have hr : run = Adjacent0020.run := rfl
  have get (i : Nat) (hi : i ≤ 2048) :
      (run 500 (40961 + i)).1 = 1 ∧ clock (40961 + i) = height i := by
    unfold clock
    rw [hr]
    exact lookup height blocks (by decide +kernel) i hi
  unfold A
  exact window (fun n => (run 500 n).1 = 1) clock get
