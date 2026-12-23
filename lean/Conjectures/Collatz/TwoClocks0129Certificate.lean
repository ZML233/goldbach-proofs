import Mathlib
/-!
Task L-collatz-two-clocks-0129-certificate.

Method.  The file defines `goR`, a fuel-bounded run with early exit.  The lemma
`rec_eq` shows that the 500-step iteration of the task statement equals `goR 500`.
The kernel then evaluates `goR` on all 8192 starts, in 32 index segments of length 256.
Each segment gives four counts.  The lemma `CK_append` adds the counts of adjacent
segments.  The first count shows that each start reaches 1.

Source of the definitions: the task statement.  The task cites the two-clock density
problem of Banthia (repository anotb/collatz-density-local, file Challenge.lean) as
the origin of the definitions.  This file does not copy code from that project.
-/
namespace Conjectures.Collatz.TwoClocks0129CertificateAux
/-- The step map of the task statement. -/
def stp (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

/-- Fuel-bounded run with early exit and a curried state.  It uses only
kernel-accelerated natural number operations, so the kernel evaluates it fast. -/
noncomputable def goR (f : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun x e u => (x, e, u))
    (fun _ ih x e u =>
      Bool.rec (motive := fun _ => Nat × Nat × Nat)
        (Bool.rec (motive := fun _ => Nat × Nat × Nat)
          (ih (Nat.div (Nat.succ (Nat.mul 3 x)) 2) (Nat.succ e) (Nat.succ u))
          (ih (Nat.div x 2) (Nat.succ e) u)
          (Nat.beq (Nat.mod x 2) 0))
        (x, e, u)
        (Nat.beq x 1))
    f

theorem goR_zero (x e u : Nat) : goR 0 x e u = (x, e, u) := rfl

theorem goR_succ (f x e u : Nat) :
    goR (f + 1) x e u =
      if x = 1 then (x, e, u)
      else if x % 2 = 0 then goR f (x / 2) (e + 1) u
      else goR f ((3 * x + 1) / 2) (e + 1) (u + 1) := by
  have hdef : goR (f + 1) x e u =
      Bool.rec (motive := fun _ => Nat × Nat × Nat)
        (Bool.rec (motive := fun _ => Nat × Nat × Nat)
          (goR f ((3 * x + 1) / 2) (e + 1) (u + 1))
          (goR f (x / 2) (e + 1) u)
          (Nat.beq (x % 2) 0))
        (x, e, u)
        (Nat.beq x 1) := rfl
  by_cases h1 : x = 1
  · have b1 : Nat.beq x 1 = true := by rw [h1]; rfl
    rw [hdef, b1, ite_eq_left h1]
  · have b1 : Nat.beq x 1 = false := by
      cases hb : Nat.beq x 1 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h1
    by_cases h2 : x % 2 = 0
    · have b2 : Nat.beq (x % 2) 0 = true := by rw [h2]; rfl
      rw [hdef, b1, b2, ite_eq_right h1, ite_eq_left h2]
    · have b2 : Nat.beq (x % 2) 0 = false := by
        cases hb : Nat.beq (x % 2) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h2
      rw [hdef, b1, b2, ite_eq_right h1, ite_eq_right h2]

theorem stp_goR : ∀ (f x e u : Nat), stp (goR f x e u) = goR (f + 1) x e u := by
  intro f
  induction f with
  | zero =>
    intro x e u
    rw [goR_succ, goR_zero, goR_zero, goR_zero]
    rfl
  | succ f ih =>
    intro x e u
    rw [goR_succ f x e u, goR_succ (f + 1) x e u]
    by_cases h1 : x = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      subst h1
      rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : x % 2 = 0
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact ih _ _ _
      · rw [ite_eq_right h2, ite_eq_right h2]
        exact ih _ _ _

/-- The iteration of the task statement equals the early-exit run. -/
theorem rec_eq (g : Nat × Nat × Nat → Nat × Nat × Nat) (hg : ∀ s, g s = stp s) :
    ∀ (f x e u : Nat),
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (x, e, u) (fun _ s => g s) f = goR f x e u := by
  intro f
  induction f with
  | zero => intro x e u; rfl
  | succ f ih =>
    intro x e u
    show g (Nat.rec (motive := fun _ => Nat × Nat × Nat) (x, e, u) (fun _ s => g s) f) = goR (f + 1) x e u
    rw [ih, hg, stp_goR]

/-- The final state of start number i. -/
noncomputable abbrev W (i : Nat) : Nat × Nat × Nat := goR 500 (262147 + 32 * i) 0 0

noncomputable abbrev p0 (i : Nat) : Bool := decide ((W i).1 = 1)

noncomputable abbrev ph (i : Nat) : Bool := decide ((W i).2.1 + (W i).2.2 ≤ 126)

noncomputable abbrev pu (i : Nat) : Bool := decide ((W i).2.2 ≤ 36)

/-- Four counts on the index segment of length L that starts at a. -/
abbrev CK (a L c0 c1 c2 c3 : Nat) : Prop :=
  ((List.range' a L).filter p0).length = c0 ∧ ((List.range' a L).filter ph).length = c1 ∧
    ((List.range' a L).filter pu).length = c2 ∧
      ((List.range' a L).filter (fun i => ph i && pu i)).length = c3

theorem CK_append (a L M c0 c1 c2 c3 d0 d1 d2 d3 : Nat)
    (h1 : CK a L c0 c1 c2 c3) (h2 : CK (a + L) M d0 d1 d2 d3) :
    CK a (L + M) (c0 + d0) (c1 + d1) (c2 + d2) (c3 + d3) := by
  have hs : List.range' a (L + M) = List.range' a L ++ List.range' (a + L) M :=
    Eq.symm List.range'_append_1
  obtain ⟨h10, h11, h12, h13⟩ := h1
  obtain ⟨h20, h21, h22, h23⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, List.filter_append, List.length_append, h10, h20]
  · rw [hs, List.filter_append, List.length_append, h11, h21]
  · rw [hs, List.filter_append, List.length_append, h12, h22]
  · rw [hs, List.filter_append, List.length_append, h13, h23]

theorem k0 : CK 0 256 256 162 119 119 := by decide +kernel
theorem k1 : CK 256 256 256 134 102 102 := by decide +kernel
theorem k2 : CK 512 256 256 130 115 115 := by decide +kernel
theorem k3 : CK 768 256 256 134 131 131 := by decide +kernel
theorem k4 : CK 1024 256 256 149 120 120 := by decide +kernel
theorem k5 : CK 1280 256 256 135 133 133 := by decide +kernel
theorem k6 : CK 1536 256 256 130 122 122 := by decide +kernel
theorem k7 : CK 1792 256 256 154 130 130 := by decide +kernel
theorem k8 : CK 2048 256 256 128 108 108 := by decide +kernel
theorem k9 : CK 2304 256 256 151 144 144 := by decide +kernel
theorem k10 : CK 2560 256 256 132 119 119 := by decide +kernel
theorem k11 : CK 2816 256 256 159 118 118 := by decide +kernel
theorem k12 : CK 3072 256 256 145 110 110 := by decide +kernel
theorem k13 : CK 3328 256 256 130 107 107 := by decide +kernel
theorem k14 : CK 3584 256 256 149 142 142 := by decide +kernel
theorem k15 : CK 3840 256 256 122 120 120 := by decide +kernel
theorem k16 : CK 4096 256 256 146 108 108 := by decide +kernel
theorem k17 : CK 4352 256 256 153 144 144 := by decide +kernel
theorem k18 : CK 4608 256 256 107 105 105 := by decide +kernel
theorem k19 : CK 4864 256 256 132 122 122 := by decide +kernel
theorem k20 : CK 5120 256 256 149 124 124 := by decide +kernel
theorem k21 : CK 5376 256 256 121 91 91 := by decide +kernel
theorem k22 : CK 5632 256 256 136 126 126 := by decide +kernel
theorem k23 : CK 5888 256 256 158 153 153 := by decide +kernel
theorem k24 : CK 6144 256 256 126 110 110 := by decide +kernel
theorem k25 : CK 6400 256 256 142 106 106 := by decide +kernel
theorem k26 : CK 6656 256 256 169 120 120 := by decide +kernel
theorem k27 : CK 6912 256 256 129 111 111 := by decide +kernel
theorem k28 : CK 7168 256 256 123 83 83 := by decide +kernel
theorem k29 : CK 7424 256 256 141 136 136 := by decide +kernel
theorem k30 : CK 7680 256 256 148 145 145 := by decide +kernel
theorem k31 : CK 7936 256 256 108 99 99 := by decide +kernel

theorem K1 : CK 0 512 512 296 221 221 :=
  CK_append 0 256 256 256 162 119 119 256 134 102 102 k0 k1
theorem K2 : CK 0 768 768 426 336 336 :=
  CK_append 0 512 256 512 296 221 221 256 130 115 115 K1 k2
theorem K3 : CK 0 1024 1024 560 467 467 :=
  CK_append 0 768 256 768 426 336 336 256 134 131 131 K2 k3
theorem K4 : CK 0 1280 1280 709 587 587 :=
  CK_append 0 1024 256 1024 560 467 467 256 149 120 120 K3 k4
theorem K5 : CK 0 1536 1536 844 720 720 :=
  CK_append 0 1280 256 1280 709 587 587 256 135 133 133 K4 k5
theorem K6 : CK 0 1792 1792 974 842 842 :=
  CK_append 0 1536 256 1536 844 720 720 256 130 122 122 K5 k6
theorem K7 : CK 0 2048 2048 1128 972 972 :=
  CK_append 0 1792 256 1792 974 842 842 256 154 130 130 K6 k7
theorem K8 : CK 0 2304 2304 1256 1080 1080 :=
  CK_append 0 2048 256 2048 1128 972 972 256 128 108 108 K7 k8
theorem K9 : CK 0 2560 2560 1407 1224 1224 :=
  CK_append 0 2304 256 2304 1256 1080 1080 256 151 144 144 K8 k9
theorem K10 : CK 0 2816 2816 1539 1343 1343 :=
  CK_append 0 2560 256 2560 1407 1224 1224 256 132 119 119 K9 k10
theorem K11 : CK 0 3072 3072 1698 1461 1461 :=
  CK_append 0 2816 256 2816 1539 1343 1343 256 159 118 118 K10 k11
theorem K12 : CK 0 3328 3328 1843 1571 1571 :=
  CK_append 0 3072 256 3072 1698 1461 1461 256 145 110 110 K11 k12
theorem K13 : CK 0 3584 3584 1973 1678 1678 :=
  CK_append 0 3328 256 3328 1843 1571 1571 256 130 107 107 K12 k13
theorem K14 : CK 0 3840 3840 2122 1820 1820 :=
  CK_append 0 3584 256 3584 1973 1678 1678 256 149 142 142 K13 k14
theorem K15 : CK 0 4096 4096 2244 1940 1940 :=
  CK_append 0 3840 256 3840 2122 1820 1820 256 122 120 120 K14 k15
theorem K16 : CK 0 4352 4352 2390 2048 2048 :=
  CK_append 0 4096 256 4096 2244 1940 1940 256 146 108 108 K15 k16
theorem K17 : CK 0 4608 4608 2543 2192 2192 :=
  CK_append 0 4352 256 4352 2390 2048 2048 256 153 144 144 K16 k17
theorem K18 : CK 0 4864 4864 2650 2297 2297 :=
  CK_append 0 4608 256 4608 2543 2192 2192 256 107 105 105 K17 k18
theorem K19 : CK 0 5120 5120 2782 2419 2419 :=
  CK_append 0 4864 256 4864 2650 2297 2297 256 132 122 122 K18 k19
theorem K20 : CK 0 5376 5376 2931 2543 2543 :=
  CK_append 0 5120 256 5120 2782 2419 2419 256 149 124 124 K19 k20
theorem K21 : CK 0 5632 5632 3052 2634 2634 :=
  CK_append 0 5376 256 5376 2931 2543 2543 256 121 91 91 K20 k21
theorem K22 : CK 0 5888 5888 3188 2760 2760 :=
  CK_append 0 5632 256 5632 3052 2634 2634 256 136 126 126 K21 k22
theorem K23 : CK 0 6144 6144 3346 2913 2913 :=
  CK_append 0 5888 256 5888 3188 2760 2760 256 158 153 153 K22 k23
theorem K24 : CK 0 6400 6400 3472 3023 3023 :=
  CK_append 0 6144 256 6144 3346 2913 2913 256 126 110 110 K23 k24
theorem K25 : CK 0 6656 6656 3614 3129 3129 :=
  CK_append 0 6400 256 6400 3472 3023 3023 256 142 106 106 K24 k25
theorem K26 : CK 0 6912 6912 3783 3249 3249 :=
  CK_append 0 6656 256 6656 3614 3129 3129 256 169 120 120 K25 k26
theorem K27 : CK 0 7168 7168 3912 3360 3360 :=
  CK_append 0 6912 256 6912 3783 3249 3249 256 129 111 111 K26 k27
theorem K28 : CK 0 7424 7424 4035 3443 3443 :=
  CK_append 0 7168 256 7168 3912 3360 3360 256 123 83 83 K27 k28
theorem K29 : CK 0 7680 7680 4176 3579 3579 :=
  CK_append 0 7424 256 7424 4035 3443 3443 256 141 136 136 K28 k29
theorem K30 : CK 0 7936 7936 4324 3724 3724 :=
  CK_append 0 7680 256 7680 4176 3579 3579 256 148 145 145 K29 k30
theorem K31 : CK 0 8192 8192 4432 3823 3823 :=
  CK_append 0 7936 256 7936 4324 3724 3724 256 108 99 99 K30 k31

theorem all1 : ∀ i : Nat, i < 8192 → (W i).1 = 1 := by
  intro i hi
  have h := K31.1
  have hlen : ((List.range' 0 8192).filter p0).length = (List.range' 0 8192).length := by
    rw [h, List.length_range']
  have hall := List.length_filter_eq_length_iff.mp hlen
  have hm : i ∈ List.range' 0 8192 := List.mem_range'_1.mpr ⟨Nat.zero_le i, by omega⟩
  exact of_decide_eq_true (hall i hm)

end Conjectures.Collatz.TwoClocks0129CertificateAux

theorem Conjectures.Collatz.TwoClocks0129Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (262147+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 126); let u := fun i : Nat => decide ((w i).2.2 ≤ 36); let xs := List.range 8192; (∀ i : Nat, i < 8192 → (w i).1 = 1) ∧ (xs.filter h).length = 4432 ∧ (xs.filter u).length = 3823 ∧ (xs.filter (fun i => h i && u i)).length = 3823) := by
  intro step run w h u xs
  have hrun : ∀ f n : Nat, run f n = Conjectures.Collatz.TwoClocks0129CertificateAux.goR f n 0 0 :=
    fun f n => Conjectures.Collatz.TwoClocks0129CertificateAux.rec_eq step (fun _ => rfl) f n 0 0
  have hw : ∀ i : Nat, w i = Conjectures.Collatz.TwoClocks0129CertificateAux.W i := by
    intro i
    have h1 := hrun 500 (262147+32*i)
    exact h1
  have hh : h = Conjectures.Collatz.TwoClocks0129CertificateAux.ph := funext fun i => by
    show decide ((w i).2.1 + (w i).2.2 ≤ 126) = decide ((Conjectures.Collatz.TwoClocks0129CertificateAux.W i).2.1 + (Conjectures.Collatz.TwoClocks0129CertificateAux.W i).2.2 ≤ 126)
    rw [hw]
  have hu : u = Conjectures.Collatz.TwoClocks0129CertificateAux.pu := funext fun i => by
    show decide ((w i).2.2 ≤ 36) = decide ((Conjectures.Collatz.TwoClocks0129CertificateAux.W i).2.2 ≤ 36)
    rw [hw]
  have hx : xs = List.range' 0 8192 := List.range_eq_range'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hw]
    exact Conjectures.Collatz.TwoClocks0129CertificateAux.all1 i hi
  · rw [hh, hx]
    exact Conjectures.Collatz.TwoClocks0129CertificateAux.K31.2.1
  · rw [hu, hx]
    exact Conjectures.Collatz.TwoClocks0129CertificateAux.K31.2.2.1
  · rw [hh, hu, hx]
    exact Conjectures.Collatz.TwoClocks0129CertificateAux.K31.2.2.2
