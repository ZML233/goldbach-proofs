import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonFifth : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∃ S : Finset (Fin 5 → Fin 7), S.card = 367 ∧ Indep 7 5 S) := by
  intro near Indep
  let vals : List ℕ := [
    700, 5208, 9716, 14567, 4669, 9177, 13692, 1393, 5852, 10360, 15211, 2912, 7420, 11054,
    3557, 8065, 12573, 617, 5132, 11698, 16549, 4250, 8758, 1261, 5769, 10284, 14792, 2493,
    9402, 13910, 1954, 6462, 15730, 3088, 7596, 12104, 148, 7057, 11565, 16423, 3781, 8240,
    12748, 792, 5300, 9808, 14659, 4768, 8933, 13441, 1485, 5944, 10452, 15303, 3004, 7519,
    14085, 2129, 6637, 11145, 15996, 3648, 373, 4881, 11790, 16641, 4342, 8850, 1360, 5525,
    10033, 14884, 2585, 9494, 14002, 2053, 6218, 10677, 15528, 3229, 7737, 12245, 289, 7156,
    11321, 16172, 3873, 8332, 12840, 884, 5392, 9907, 14415, 4517, 9025, 13533, 1577, 6036,
    15402, 2760, 7268, 14177, 2221, 6729, 11237, 3747, 7912, 12420, 464, 4972, 11881, 16732,
    1109, 5617, 10125, 14976, 2677, 9593, 13758, 1802, 6310, 10769, 15620, 3321, 7829, 12344,
    45, 6954, 11462, 16313, 4014, 8473, 983, 5148, 9656, 14507, 4609, 9117, 13625, 6135,
    10300, 15151, 2852, 7360, 14269, 2313, 6828, 10993, 3496, 8004, 12512, 556, 5064, 11980,
    16488, 4189, 8697, 13156, 1200, 5708, 15075, 2433, 9342, 13850, 1894, 6402, 10861, 15712,
    3420, 7585, 12093, 137, 7046, 11554, 16405, 8572, 12737, 781, 5289, 9797, 14648, 4750,
    9216, 13381, 5884, 10392, 15243, 2944, 7452, 14368, 2069, 6577, 11085, 3588, 8096, 12604,
    655, 4820, 11729, 16580, 4281, 8789, 13248, 5807, 9972, 14823, 2524, 9433, 13941, 1985,
    10960, 15468, 3169, 7677, 12185, 229, 7138, 11653, 16161, 3862, 8321, 12829, 873, 5381,
    9889, 14747, 4506, 9014, 13522, 6025, 10533, 15384, 3043, 7208, 14117, 2161, 6669, 11177,
    8195, 12360, 404, 4912, 11821, 4373, 8888, 13347, 1048, 5556, 10064, 14040, 10708, 6012,
    10520, 15371, 3079, 7244, 2197, 6705, 11213, 16064, 8231, 440, 4948, 11857, 16708, 4409,
    8875, 13677, 1035, 5543, 10051, 14902, 2603, 9512, 1728, 6236, 10695, 15546, 3247, 7755,
    314, 6880, 11388, 16239, 3940, 8399, 951, 5466, 9631, 14482, 4584, 9092, 13600, 1644,
    6110, 15120, 2821, 7329, 2282, 6790, 11305, 3465, 7973, 525, 5033, 11942, 16800, 4158,
    8666, 1169, 5677, 10185, 15036, 2695, 9261, 13769, 1813, 6321, 10780, 15631, 7847, 56,
    6965, 11473, 16324, 4025, 12999, 10612, 8491, 1292, 10879, 1566, 14238, 15795, 16329, 1741,
    12981, 9525, 2380, 4440, 6545, 11402, 6249, 8606, 4106, 1376, 15887, 3680, 3332, 12012,
    12263, 12277, 12739, 15813, 10551, 10217, 12672, 13065, 13266, 12824, 12095, 15905, 12907, 859,
    215, 5367, 1553]
  let digitApart := fun (u v : ℕ) =>
    let r := (u % 7 + 7 - v % 7) % 7
    Nat.ble 2 r && Nat.ble r 5
  let apart := fun (x y : ℕ) =>
    digitApart x y || digitApart (x/7) (y/7) || digitApart (x/49) (y/49) ||
    digitApart (x/343) (y/343) || digitApart (x/2401) (y/2401)
  have hv : vals.Pairwise (fun x y => apart x y = true) := by
    unfold vals apart digitApart
    decide +kernel
  let word := fun (x : ℕ) (i : Fin 5) =>
    (⟨x / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
  let sep := fun (x y : Fin 5 → Fin 7) => ∃ i, ¬ near 7 (x i) (y i)
  have sound : ∀ a b : Fin 7, digitApart a.val b.val = true → ¬ near 7 a b := by
    unfold near digitApart
    decide +kernel
  have coord (x y : ℕ) (i : Fin 5)
      (h : digitApart (x / 7 ^ i.val) (y / 7 ^ i.val) = true) :
      sep (word x) (word y) := by
    refine ⟨i, sound _ _ ?_⟩
    simpa only [word, digitApart, Nat.mod_mod] using h
  have ok : (vals.map word).Pairwise sep := by
    apply List.pairwise_map.mpr
    apply hv.imp
    intro x y h
    simp only [apart, Bool.or_eq_true] at h
    rcases h with (((h|h)|h)|h)|h
    · exact coord x y 0 (by simpa using h)
    · exact coord x y 1 h
    · exact coord x y 2 h
    · exact coord x y 3 h
    · exact coord x y 4 h
  have hn : (vals.map word).Nodup := by
    apply ok.imp
    rintro x y ⟨i, h⟩ e
    exact h (Or.inl (congrFun e i))
  letI : Std.Symm sep := ⟨by
    rintro x y ⟨i, h⟩
    refine ⟨i, ?_⟩
    rintro (he | hl | hr)
    · exact h (Or.inl he.symm)
    · exact h (Or.inr (Or.inr hl))
    · exact h (Or.inr (Or.inl hr))⟩
  refine ⟨(vals.map word).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hn, List.length_map]
    unfold vals
    decide +kernel
  · intro x hx y hy hne
    exact ok.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hne
