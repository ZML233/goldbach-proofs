import Mathlib.Init

-- Ordinary step count as in Ya-Ping Lu's A153330 question, described by
-- SatoriYoukai/collatz-step-differences-lean4 at d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Adapted from the packed certificate method of csz-2301, AdjacentWindows0008Certificate
-- in goldbach-proofs at 975de98224de5e144e700b8411871e16a119d9c7 (Apache-2.0).
-- New data, stopping lemma, boundary handling and extrema for window 0016.
namespace Adjacent0016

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
  let s := run 196 (32769 + i)
  s.1 == 1 && (s.2.1 + s.2.2 == f i)

def block (f : Nat → Nat) (q : Nat) : Bool :=
  (List.range 64).all (fun r => valid f (64 * q + r))

set_option maxRecDepth 16384 in
theorem lookup (f : Nat → Nat) (blocks : ∀ q < 32, block f q = true)
    (last : valid f 2048 = true) (i : Nat) (hi : i ≤ 2048) :
    (run 500 (32769 + i)).1 = 1 ∧ H (32769 + i) = f i := by
  have h : valid f i = true := by
    by_cases edge : i = 2048
    · exact edge.symm ▸ last
    have hb := blocks (i / 64) (by omega)
    unfold block at hb
    have hr := List.all_eq_true.mp hb (i % 64) (List.mem_range.mpr (by omega))
    rwa [Nat.div_add_mod] at hr
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  unfold H
  rw [show run 500 (32769 + i) = run 196 (32769 + i) from stopped _ _ h.1 304]
  exact h

-- Keep the window arithmetic independent of the computation of each trajectory.
theorem compareTimes (arrival : Nat → Prop) (clock f : Nat → Nat)
    (get : ∀ i ≤ 2048, arrival (32769 + i) ∧ clock (32769 + i) = f i)
    (bounds : (List.range 2048).all (fun i =>
        decide (f (i+1) ≤ f i + 230) && decide (f i ≤ f (i+1) + 282)) = true)
    (drop : f 1470 = f 1471 + 282) (rise : f 1470 = f 1469 + 230)
    (ties : ((List.range 2048).filter (fun i => f i == f (i+1))).length = 893) :
    (∀ n : Nat, 32769 ≤ n → n ≤ 34816 → arrival n ∧ arrival (n+1) ∧
      clock (n+1) ≤ clock n + 230 ∧ clock n ≤ clock (n+1) + 282) ∧
    clock 34239 = clock 34240 + 282 ∧ clock 34239 = clock 34238 + 230 ∧
    ((List.range 2048).filter (fun i => clock (32769+i) == clock (32769+i+1))).length = 893 := by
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
  · exact (get 1470 (by decide)).2.trans
      (drop.trans (congrArg (· + 282) (get 1471 (by decide)).2.symm))
  · exact (get 1470 (by decide)).2.trans
      (rise.trans (congrArg (· + 230) (get 1469 (by decide)).2.symm))
  · have eq : (List.range 2048).filter (fun i => clock (32769+i) == clock (32769+i+1)) =
        (List.range 2048).filter (fun i => f i == f (i+1)) := by
      apply List.filter_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [(get i (by omega)).2, Nat.add_assoc, (get (i+1) (by omega)).2]
    exact (congrArg List.length eq).trans ties

-- The low nine bits store H 32769, followed by the other 2048 times.
def height (i : Nat) : Nat :=
  let packed : Nat := 0xad0b9bcde6f37954a05028331985028140a08e2833198cc661bd1c81471bd98cc662391cba47154aaba5d15574315d154aa8e47154aa36470d86c361b0d86c501b238623118a814036471bcde6f379bc6c6f1b2391c361b0c462311b140de6f378d862ad189bca05028140a08e18c5d5aad56a18a08e282391c50280d86c3628205023118a8062a018a391c8e472391c8118a81404321ab4864321a05028e47205028e472b50281408d91c36472b51c8e472391c81472391c8140a19028e408d86c3118ab55a36188d86c361b2386ccc1b2b51c8e470d86c8e189bcdead568d95a36568d86c8e470d86c36471bc6c361b0d91cad470d86c361b0d86cad472046c361b188486212188c424121bcdead122b55aad569bd5aa056ab55aad56ab55a3618bacde6f37be1023640a050281409bcde36409bd5aad5690c6c6f1b1bc6c361b0d86c431b10c86814090d02814087038361b2b55aad1b3add6361b2e86cad1b2b46c361b2391cad1b238a050282395a8e56954aaad56870381c5690d1c8e471544855121415aad56ab55a5012154a05028280a04328140a05028140a050282050250282b4a0ad282b55aad568703850122395aad5690cde503790c866f37940a01c379415aad56a0438810e14086432190c86500e10c864321a3886432190c861c0e140a0500e2391c1c0e07038ad0e204381c0e140a0500e2391c5028238a050282fd7e1c0e20502810e33102814094038360e2b55aad56940a0430e1bca050281bca06f281bcde50282b55a50280d86c502810ca0ad282b486432190c86d9123add68140a05028140ab55aad56ab55aad569415aad569555a3656a94a05028070388e568d86c8140a05028140a391c1c0e140a0810e1bcde81408d9024340b30381c0e2954a500e4d8a050281bca043280d86c502810c8643280d86c361b0d838500e1886c361b0d86c500e280a050282b48636218d86c43218d86c3621a05024321a0486ad2190d02814090c86500e33198ad56ab55aeb56940a04321ab55a4321b310281409548655219415aad56ab55acc21ab55a814094102ad40ab55a24122b55aad12140a0ad569415a5056afca05028140a050122b55a8140a0502ad40a391c50282b55aad28331028140940a0cc280a4a05028140a081280a540a050239028e408a4528140a81402940940a02914a80526214989028140a8140a012365b2cc6615598a0662814050282050250281bca05028154a081282b4aa552aa0502cc281d0e8552a954aa812a954aa8140b3198cc40954aa8140955025540955028140954aa55409bcaa552ab3048cc121bcde24121bcde6f121bcde6f379bd026240a3886432190c868e40ab51c8e47330de6f379bcde6f37954aa5537954aa6f378ecde6237988de6f379bcde3b408ecaa552a8ecaa3b2a954aa552a8ec76242a9bcde6f378ec483b121bc763b1d8ec7655120ec763b1d9bc766f1d954aa241224d26cc120a452cc6615598cc661bcaa552a8a45229121bcde29149bc526f149bcde552a954aa552ac28aa552a8ecaa432a90c763b1d954aacc2ab3198cc66330aa3b2a8ec76552a8ec763b2ab31983b1d8ec76551da04763b1da0502811233198a05028140625028140ad568ec76ad569bcde6f37a395abf56a80763b1d954aa6256954aaa0502814055500ec76552a8ec763b2a8ec763b1da8076431d8ecaa552a90c86432ab30c462310ed403b500ec76a05028140a05020540a050330aacc2a90d98cc6620502432aa8086432190d02434090c86814090c86434090c86241228048621218940a050188c4432a9bcde6f379bcdead3790c86623110c86623133086432190cc443311d086432190c866f3110c864321bac86432190c86241228140a01210c86432190c864321a80864321a8140431212090432190c864821a8140432190c86432190c86432190c86eb21a81028140a05026f2190c8643219d0866f219bcde4321c2a14432190c864321a8086a0219d08643218a452291228140a050280de29379d0e86f3790c868137bad40a0501bd028e40a3940a050205028e4090c864321ab48629219bcde81409bcde6f4090c8629149bc526f14a3852291490c862940bad40a05020452431490c86291490c864314a80864321a80485a121d0e8743a10c8674121691c8e47168864321a0502432190c864321a391c8140969028e409d0b45a2d205027412239d6eb7590ce8433a1d0e8743a12090813a10c86432190d0243409d0e8743a1d0e843409d0e88140bad025a40968b481409d0e87440a8140a05028140745010d40a05028140a040a8140743a10ce85a3a0d86c8140a8140a04096940a05010d025a4090d7ebf5f90c864340b308643218d886432190c864321968b44321b319843218d88636219d06c361b0d86c3612168b45a2d0d86c621b188c4361b33198431b16998cc662fc86bf21afd7ebf5f90c867421badd643219d08643218a4524321afd7e43218a4524321afc86292198902814090c866221a05028140a80c429312814062310a45229310a540a05023902bf409d05229148a452a040a04c46231188528e14a391c2914a05028114988c429149885243149d0e8743a1d0e8744090c864321afc86672190c86814090c868140988c4623118902624098940a050281406240a391ca0501d14074501d0e88140988c462409e4f26231280c462312fd40a050188c4a040988c46231188c448312391ca0500a45229502fd028140a39410a502391c8e472391cbf5028140a05028102434090c86814090c86bf4090c86bf5f8a57e625fa817ebf5f988c4624092090ad56c295a485692090291492090291492086432192052bf149d0864321a05029314a4d266231188c4433110c868140a8140a040988c44321a80862921988864321988c462409e540a0501e4527914988c429149d0e87414a4ce8743a24d026240a812693499d0e893409886c361b280e8363a0a452743a42a150a3a281402914a8052bf14a80e8743a1d0e86240a817ebf5f9e4529314afd7e2914afd7e2914afd7ebf5fafc52a0149e540a050281406214b79bc2914a8052a014a81402914988c4a014a8140a0500a54062501545229149d0e87414954aaa05018940625010c862914988c46214a4d40a05015452de14bace8743a28140eb14988e8743a1894036501d0e8a0500d86c74500d86c743a0d8e8363a0d86c361b0d86c62
  (packed >>> (9 * i)) % 512

-- Each kernel check covers 64 inputs. The extra neighbor is checked separately.
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
theorem blocks : ∀ q < 32, block height q = true := by
  iterate 32
    refine Nat.forall_lt_succ_right.mpr ⟨?_, by decide +kernel⟩
  intro q hq
  omega

end Adjacent0016

open Adjacent0016

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem Conjectures.Collatz.AdjacentWindows0016Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 32769 ≤ n → n ≤ 34816 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 34239 = H 34240 + 282 ∧ H 34239 = H 34238 + 230 ∧ ((List.range 2048).filter (fun i => H (32769+i) == H (32769+i+1))).length = 893) := by
  intro step run clock A
  -- Identify the recursors before projecting a symbolic 500-step run.
  have hr : run = Adjacent0016.run := rfl
  have get (i : Nat) (hi : i ≤ 2048) :
      (run 500 (32769 + i)).1 = 1 ∧ clock (32769 + i) = height i := by
    unfold clock
    rw [hr]
    exact lookup height blocks (by decide +kernel) i hi
  unfold A
  refine compareTimes (fun n => (run 500 n).1 = 1) clock height get ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
