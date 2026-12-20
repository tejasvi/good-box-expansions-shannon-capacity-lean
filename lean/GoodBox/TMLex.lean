import GoodBox.TMBasic

/-!
# Section 6: Proof of Lemma 6.1 (`GoodBox.lem_tm_lex`)

Proves **Lemma 6.1** (`GoodBox.lem_tm_lex : GoodBox.stmt_lem_tm_lex`) by induction on `k`:
* Part (1): every `0`-starting shift of `U_k = tmWord k` satisfies `σ^j(U_k) ≤_lex U_k`.
* Part (2): every anti-periodic word `W` (`σ^{2^k}(W) = W̄`) admits a `0`-starting shift
  `σ^j(W) ≥_lex U_k` (`j < 2 * 2^k`), proved via forbidden factors `000`/`111`,
  `11011`/`110101`/`00100`/`001010`, and factorization through `tmSub`.
-/

namespace GoodBox

namespace TMProof

private theorem tm_lex_part1_step {k : ℕ}
    (ih1 : ∀ j : ℤ, wordShift (tmWord k) j 0 = false → rayLexLe (wordShift (tmWord k) j) (tmWord k))
    (j : ℤ) (hj0 : wordShift (tmWord (k + 1)) j 0 = false) :
    rayLexLe (wordShift (tmWord (k + 1)) j) (tmWord (k + 1)) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with heven | hodd
  · have hj : j = 2 * (j / 2) := by omega
    rw [hj, tmWord_succ, wordShift_tmSub] at hj0 ⊢
    have h0 : wordShift (tmWord k) (j / 2) 0 = false := by
      have := tmSub_two_mul (wordShift (tmWord k) (j / 2)) 0
      simpa only [mul_zero, hj0] using this.symm
    exact rayLexLe_tmSub (ih1 (j / 2) h0)
  · have hj : j = 2 * (j / 2) + 1 := by omega
    have hpre := tmWord_prefix_one (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have h1 : wordShift (tmWord (k + 1)) j 1 = tmWord k (j / 2 + 1) := by
      unfold wordShift
      have heq : (1 : ℤ) + j = 2 * (j / 2 + 1) := by omega
      rw [heq, tmWord_succ, tmSub_two_mul]
    have h2 : wordShift (tmWord (k + 1)) j 2 = !(tmWord k (j / 2 + 1)) := by
      unfold wordShift
      have heq : (2 : ℤ) + j = 2 * (j / 2 + 1) + 1 := by omega
      rw [heq, tmWord_succ, tmSub_two_mul_add_one]
    cases hb : tmWord k (j / 2 + 1)
    · right
      refine ⟨1, fun m hm => ?_, ?_, hpre.2.1⟩
      · have hm0 : m = 0 := by omega
        subst hm0; exact hj0.trans hpre.1.symm
      · rw [Nat.cast_one, h1, hb]
    · right
      refine ⟨2, fun m hm => ?_, ?_, hpre.2.2.1⟩
      · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact hj0.trans hpre.1.symm
        · rw [Nat.cast_one, h1, hb, hpre.2.1]
      · rw [Nat.cast_ofNat, h2, hb]; rfl

private theorem bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

private theorem tm_lex_part2_step {k : ℕ}
    (ih2 : ∀ W : ℤ → Bool, wordShift W (2 ^ k : ℤ) = wordComp W →
      ∃ j : ℕ, j < 2 * 2 ^ k ∧ wordShift W (j : ℤ) 0 = false ∧ rayLexLe (tmWord k) (wordShift W (j : ℤ)))
    (W : ℤ → Bool) (hanti : wordShift W (2 ^ (k + 1) : ℤ) = wordComp W) :
    ∃ j : ℕ, j < 2 * 2 ^ (k + 1) ∧ wordShift W (j : ℤ) 0 = false ∧
      rayLexLe (tmWord (k + 1)) (wordShift W (j : ℤ)) := by
  classical
  set d : ℕ := 2 ^ (k + 1)
  have hd_pos : 0 < d := Nat.two_pow_pos (k + 1)
  have hW_anti : ∀ i : ℤ, W (i + (d : ℤ)) = !(W i) := fun i => congrFun hanti i
  have hW_anti_sub : ∀ i : ℤ, W (i - (d : ℤ)) = !(W i) := fun i => by
    have h := hW_anti (i - (d : ℤ))
    rw [sub_add_cancel] at h
    rw [h, Bool.not_not]
  have hW_per : ∀ i : ℤ, W (i + 2 * (d : ℤ)) = W i := fun i => by
    have heq : i + 2 * (d : ℤ) = (i + (d : ℤ)) + (d : ℤ) := by ring
    rw [heq, hW_anti, hW_anti, Bool.not_not]
  have hW_shift_mod : ∀ r : ℤ, wordShift W r = wordShift W ((r % (2 * (d : ℤ))).toNat : ℤ) := by
    intro r
    have hnonneg : 0 ≤ r % (2 * (d : ℤ)) := Int.emod_nonneg r (by omega)
    rw [Int.toNat_of_nonneg hnonneg]
    have hq : r = r % (2 * (d : ℤ)) + (2 * (d : ℤ)) * (r / (2 * (d : ℤ))) := by
      have := Int.mul_ediv_add_emod r (2 * (d : ℤ)); linarith
    ext i
    unfold wordShift
    have hper_z : ∀ (q : ℤ) (x : ℤ), W (x + (2 * (d : ℤ)) * q) = W x := by
      intro q
      refine Int.induction_on q (by intro x; simp) ?_ ?_
      · intro n ih x
        have heq : x + (2 * (d : ℤ)) * ((n : ℤ) + 1) = (x + (2 * (d : ℤ)) * (n : ℤ)) + 2 * (d : ℤ) := by
          ring
        rw [heq, hW_per, ih]
      · intro n ih x
        have heq : x + (2 * (d : ℤ)) * (-(n : ℤ) - 1) + 2 * (d : ℤ) =
            x + (2 * (d : ℤ)) * (-(n : ℤ)) := by ring
        rw [← hW_per (x + (2 * (d : ℤ)) * (-(n : ℤ) - 1)), heq, ih]
    conv_lhs => rw [hq, ← add_assoc, hper_z]
  by_contra hcontra
  push Not at hcontra
  have hLt : ∀ r : ℤ, W r = false → rayLexLt (wordShift W r) (tmWord (k + 1)) := by
    intro r hr
    set j : ℕ := (r % (2 * (d : ℤ))).toNat
    have hj_lt : j < 2 * d := by
      have h1 := Int.emod_nonneg r (by omega : (2 * (d : ℤ)) ≠ 0)
      have h2 := Int.emod_lt_of_pos r (by omega : (0 : ℤ) < 2 * (d : ℤ))
      omega
    have hsh : wordShift W r = wordShift W (j : ℤ) := hW_shift_mod r
    have hj0 : wordShift W (j : ℤ) 0 = false := by
      rw [← hsh]; unfold wordShift; simpa only [zero_add] using hr
    rw [hsh]
    exact not_rayLexLe_iff.1 (hcontra j hj_lt hj0)
  have hpre := tmWord_prefix_one (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  -- Bullet 1: no `111` and no `000`.
  have hno111 : ∀ i : ℤ, ¬ (W i = true ∧ W (i + 1) = true ∧ W (i + 2) = true) := by
    rintro i ⟨hi0, hi1, hi2⟩
    have hex : ∃ t : ℕ, W (i - (t : ℤ)) = false := ⟨d, by rw [hW_anti_sub, hi0]; rfl⟩
    let t := Nat.find hex
    have ht_spec : W (i - (t : ℤ)) = false := Nat.find_spec hex
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, Nat.cast_zero, sub_zero, hi0] at ht_spec
      exact Bool.noConfusion ht_spec
    have ht_true : ∀ s : ℕ, s < t → W (i - (s : ℤ)) = true := fun s hs =>
      Bool.eq_true_of_not_eq_false (Nat.find_min hex hs)
    let r : ℤ := i - (t : ℤ)
    have hr0 : wordShift W r 0 = false := by unfold wordShift; rw [zero_add]; exact ht_spec
    have hr1 : wordShift W r 1 = true := by
      unfold wordShift
      have heq : (1 : ℤ) + r = i - ((t - 1 : ℕ) : ℤ) := by dsimp only [r]; omega
      rw [heq]; exact ht_true (t - 1) (by omega)
    have hr2 : wordShift W r 2 = true := by
      unfold wordShift
      by_cases ht1 : t = 1
      · have heq : (2 : ℤ) + r = i + 1 := by dsimp only [r]; omega
        rw [heq]; exact hi1
      · have heq : (2 : ℤ) + r = i - ((t - 2 : ℕ) : ℤ) := by dsimp only [r]; omega
        rw [heq]; exact ht_true (t - 2) (by omega)
    have hr3 : wordShift W r 3 = true := by
      unfold wordShift
      by_cases ht1 : t = 1
      · have heq : (3 : ℤ) + r = i + 2 := by dsimp only [r]; omega
        rw [heq]; exact hi2
      · by_cases ht2 : t = 2
        · have heq : (3 : ℤ) + r = i + 1 := by dsimp only [r]; omega
          rw [heq]; exact hi1
        · have heq : (3 : ℤ) + r = i - ((t - 3 : ℕ) : ℤ) := by dsimp only [r]; omega
          rw [heq]; exact ht_true (t - 3) (by omega)
    refine not_rayLexLt_of_prefix (n := 3) ?_ hr3 hpre.2.2.2 (hLt r ht_spec)
    intro m hm
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · exact hr0.trans hpre.1.symm
    · exact hr1.trans hpre.2.1.symm
    · exact hr2.trans hpre.2.2.1.symm
  have hno000 : ∀ i : ℤ, ¬ (W i = false ∧ W (i + 1) = false ∧ W (i + 2) = false) := by
    rintro i ⟨h0, h1, h2⟩
    refine hno111 (i + (d : ℤ)) ⟨?_, ?_, ?_⟩
    · rw [hW_anti, h0]; rfl
    · rw [show i + (d : ℤ) + 1 = (i + 1) + (d : ℤ) by ring, hW_anti, h1]; rfl
    · rw [show i + (d : ℤ) + 2 = (i + 2) + (d : ℤ) by ring, hW_anti, h2]; rfl
  -- Bullet 2: no `11011`, no `110101`, and complements `00100`, `001010`.
  have hno11011 : ∀ i : ℤ, ¬ (W i = true ∧ W (i + 1) = true ∧ W (i + 2) = false ∧
      W (i + 3) = true ∧ W (i + 4) = true) := by
    rintro i ⟨hi0, hi1, hi2, hi3, hi4⟩
    have hm1 : W (i - 1) = false := by
      cases h : W (i - 1)
      · rfl
      · exact absurd ⟨h, by simpa only [sub_add_cancel] using hi0,
          by simpa only [show i - 1 + 2 = i + 1 by ring] using hi1⟩ (hno111 (i - 1))
    let r : ℤ := i - 1
    have hsh : ∀ m : ℕ, wordShift W r m = W (r + m) := fun m => by unfold wordShift; rw [add_comm]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine not_rayLexLt_of_prefix (n := 4) ?_ ?_ tmWord_one_four (hLt r hm1)
      · intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [hsh, Nat.cast_zero, add_zero, hm1, hpre.1]
        · rw [hsh, Nat.cast_one, show r + 1 = i by omega, hi0, hpre.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 2 = i + 1 by omega, hi1, hpre.2.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 3 = i + 2 by omega, hi2, hpre.2.2.2]
      · rw [hsh, Nat.cast_ofNat, show r + 4 = i + 3 by omega, hi3]
    · have hpre2 := tmWord_prefix_ge_two (k + 1) (by omega)
      refine not_rayLexLt_of_prefix (n := 5) ?_ ?_ hpre2.2.1 (hLt r hm1)
      · intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · rw [hsh, Nat.cast_zero, add_zero, hm1, hpre.1]
        · rw [hsh, Nat.cast_one, show r + 1 = i by omega, hi0, hpre.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 2 = i + 1 by omega, hi1, hpre.2.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 3 = i + 2 by omega, hi2, hpre.2.2.2]
        · rw [hsh, Nat.cast_ofNat, show r + 4 = i + 3 by omega, hi3, hpre2.1]
      · rw [hsh, Nat.cast_ofNat, show r + 5 = i + 4 by omega, hi4]
  have hno110101 : ∀ i : ℤ, ¬ (W i = true ∧ W (i + 1) = true ∧ W (i + 2) = false ∧
      W (i + 3) = true ∧ W (i + 4) = false ∧ W (i + 5) = true) := by
    rintro i ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
    have hm1 : W (i - 1) = false := by
      cases h : W (i - 1)
      · rfl
      · exact absurd ⟨h, by simpa only [sub_add_cancel] using hi0,
          by simpa only [show i - 1 + 2 = i + 1 by ring] using hi1⟩ (hno111 (i - 1))
    let r : ℤ := i - 1
    have hsh : ∀ m : ℕ, wordShift W r m = W (r + m) := fun m => by unfold wordShift; rw [add_comm]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine not_rayLexLt_of_prefix (n := 4) ?_ ?_ tmWord_one_four (hLt r hm1)
      · intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [hsh, Nat.cast_zero, add_zero, hm1, hpre.1]
        · rw [hsh, Nat.cast_one, show r + 1 = i by omega, hi0, hpre.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 2 = i + 1 by omega, hi1, hpre.2.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 3 = i + 2 by omega, hi2, hpre.2.2.2]
      · rw [hsh, Nat.cast_ofNat, show r + 4 = i + 3 by omega, hi3]
    · have hpre2 := tmWord_prefix_ge_two (k + 1) (by omega)
      refine not_rayLexLt_of_prefix (n := 6) ?_ ?_ hpre2.2.2 (hLt r hm1)
      · intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hsh, Nat.cast_zero, add_zero, hm1, hpre.1]
        · rw [hsh, Nat.cast_one, show r + 1 = i by omega, hi0, hpre.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 2 = i + 1 by omega, hi1, hpre.2.2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 3 = i + 2 by omega, hi2, hpre.2.2.2]
        · rw [hsh, Nat.cast_ofNat, show r + 4 = i + 3 by omega, hi3, hpre2.1]
        · rw [hsh, Nat.cast_ofNat, show r + 5 = i + 4 by omega, hi4, hpre2.2.1]
      · rw [hsh, Nat.cast_ofNat, show r + 6 = i + 5 by omega, hi5]
  have hno00100 : ∀ i : ℤ, ¬ (W i = false ∧ W (i + 1) = false ∧ W (i + 2) = true ∧
      W (i + 3) = false ∧ W (i + 4) = false) := by
    rintro i ⟨h0, h1, h2, h3, h4⟩
    refine hno11011 (i + (d : ℤ)) ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hW_anti, h0]; rfl
    · rw [show i + (d : ℤ) + 1 = (i + 1) + (d : ℤ) by ring, hW_anti, h1]; rfl
    · rw [show i + (d : ℤ) + 2 = (i + 2) + (d : ℤ) by ring, hW_anti, h2]; rfl
    · rw [show i + (d : ℤ) + 3 = (i + 3) + (d : ℤ) by ring, hW_anti, h3]; rfl
    · rw [show i + (d : ℤ) + 4 = (i + 4) + (d : ℤ) by ring, hW_anti, h4]; rfl
  have hno001010 : ∀ i : ℤ, ¬ (W i = false ∧ W (i + 1) = false ∧ W (i + 2) = true ∧
      W (i + 3) = false ∧ W (i + 4) = true ∧ W (i + 5) = false) := by
    rintro i ⟨h0, h1, h2, h3, h4, h5⟩
    refine hno110101 (i + (d : ℤ)) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW_anti, h0]; rfl
    · rw [show i + (d : ℤ) + 1 = (i + 1) + (d : ℤ) by ring, hW_anti, h1]; rfl
    · rw [show i + (d : ℤ) + 2 = (i + 2) + (d : ℤ) by ring, hW_anti, h2]; rfl
    · rw [show i + (d : ℤ) + 3 = (i + 3) + (d : ℤ) by ring, hW_anti, h3]; rfl
    · rw [show i + (d : ℤ) + 4 = (i + 4) + (d : ℤ) by ring, hW_anti, h4]; rfl
    · rw [show i + (d : ℤ) + 5 = (i + 5) + (d : ℤ) by ring, hW_anti, h5]; rfl
  -- Bullet 3: existence of a length-2 run and factorization `wordShift W (i₀ + 1) = tmSub W'`.
  have hex_run : ∃ i₀ : ℤ, W i₀ = W (i₀ + 1) := by
    by_contra halt
    push Not at halt
    have h2n : ∀ n : ℕ, W (2 * (n : ℤ)) = W 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : W (2 * (n : ℤ)) ≠ W (2 * (n : ℤ) + 1) := halt _
        have h2 : W (2 * (n : ℤ) + 1) ≠ W (2 * (n : ℤ) + 2) := by
          have := halt (2 * (n : ℤ) + 1)
          rwa [show 2 * (n : ℤ) + 1 + 1 = 2 * (n : ℤ) + 2 by ring] at this
        have heq : 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
        rw [heq]
        exact (bool_eq_of_ne_of_ne h1 h2).symm.trans ih
    have hdk : W (d : ℤ) = W 0 := by
      have heq : (d : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by dsimp only [d]; rw [pow_succ']; push_cast; ring
      rw [heq]; exact h2n (2 ^ k)
    have hne : W (d : ℤ) = !(W 0) := by simpa only [zero_add] using hW_anti 0
    rw [hdk] at hne
    cases h0 : W 0 <;> rw [h0] at hne <;> exact Bool.noConfusion hne
  obtain ⟨i₀, hi₀⟩ := hex_run
  have hstep_nat : ∀ n : ℕ, ∀ i : ℤ, W i = W (i + 1) →
      W (i + 1 + 2 * (n : ℤ)) ≠ W (i + 1 + 2 * (n : ℤ) + 1) := by
    intro n
    refine Nat.strongRecOn n fun n ih i hi => ?_
    cases hWi : W i
    · have hWi1 : W (i + 1) = false := hi.symm.trans hWi
      have hWi2 : W (i + 2) = true := by
        cases h : W (i + 2)
        · exact absurd ⟨hWi, hWi1, h⟩ (hno000 i)
        · rfl
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp only [Nat.cast_zero, mul_zero, add_zero, hWi1]
        rw [show i + 1 + 1 = i + 2 by ring, hWi2]; decide
      · cases hWi3 : W (i + 3)
        · have hWi4 : W (i + 4) = true := by
            cases h : W (i + 4)
            · exact absurd ⟨hWi, hWi1, hWi2, hWi3, h⟩ (hno00100 i)
            · rfl
          rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
          · rw [show i + 1 + 2 * ((1 : ℕ) : ℤ) = i + 3 by push_cast; ring,
              show i + 3 + 1 = i + 4 by ring, hWi3, hWi4]; decide
          · have hWi5 : W (i + 5) = true := by
              cases h : W (i + 5)
              · exact absurd ⟨hWi, hWi1, hWi2, hWi3, hWi4, h⟩ (hno001010 i)
              · rfl
            have hrun : W (i + 4) = W (i + 4 + 1) := by
              rw [show i + 4 + 1 = i + 5 by ring, hWi4, hWi5]
            have hrec := ih (n - 2) (by omega) (i + 4) hrun
            have heq1 : i + 4 + 1 + 2 * ((n - 2 : ℕ) : ℤ) = i + 1 + 2 * (n : ℤ) := by omega
            rwa [heq1] at hrec
        · have hrun : W (i + 2) = W (i + 2 + 1) := by
            rw [show i + 2 + 1 = i + 3 by ring, hWi2, hWi3]
          have hrec := ih (n - 1) (by omega) (i + 2) hrun
          have heq1 : i + 2 + 1 + 2 * ((n - 1 : ℕ) : ℤ) = i + 1 + 2 * (n : ℤ) := by omega
          rwa [heq1] at hrec
    · have hWi1 : W (i + 1) = true := hi.symm.trans hWi
      have hWi2 : W (i + 2) = false := by
        cases h : W (i + 2)
        · rfl
        · exact absurd ⟨hWi, hWi1, h⟩ (hno111 i)
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp only [Nat.cast_zero, mul_zero, add_zero, hWi1]
        rw [show i + 1 + 1 = i + 2 by ring, hWi2]; decide
      · cases hWi3 : W (i + 3)
        · have hrun : W (i + 2) = W (i + 2 + 1) := by
            rw [show i + 2 + 1 = i + 3 by ring, hWi2, hWi3]
          have hrec := ih (n - 1) (by omega) (i + 2) hrun
          have heq1 : i + 2 + 1 + 2 * ((n - 1 : ℕ) : ℤ) = i + 1 + 2 * (n : ℤ) := by omega
          rwa [heq1] at hrec
        · have hWi4 : W (i + 4) = false := by
            cases h : W (i + 4)
            · rfl
            · exact absurd ⟨hWi, hWi1, hWi2, hWi3, h⟩ (hno11011 i)
          rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
          · rw [show i + 1 + 2 * ((1 : ℕ) : ℤ) = i + 3 by push_cast; ring,
              show i + 3 + 1 = i + 4 by ring, hWi3, hWi4]; decide
          · have hWi5 : W (i + 5) = false := by
              cases h : W (i + 5)
              · rfl
              · exact absurd ⟨hWi, hWi1, hWi2, hWi3, hWi4, h⟩ (hno110101 i)
            have hrun : W (i + 4) = W (i + 4 + 1) := by
              rw [show i + 4 + 1 = i + 5 by ring, hWi4, hWi5]
            have hrec := ih (n - 2) (by omega) (i + 4) hrun
            have heq1 : i + 4 + 1 + 2 * ((n - 2 : ℕ) : ℤ) = i + 1 + 2 * (n : ℤ) := by omega
            rwa [heq1] at hrec
  let W₁ : ℤ → Bool := wordShift W (i₀ + 1)
  have hW₁_pair : ∀ j : ℤ, W₁ (2 * j + 1) = !(W₁ (2 * j)) := by
    intro j
    have hper_t : ∀ (t : ℕ) (x : ℤ), W (x + (t : ℤ) * (2 * (d : ℤ))) = W x := by
      intro t
      induction t with
      | zero => intro x; simp
      | succ t ih =>
        intro x
        have heq : x + ((t + 1 : ℕ) : ℤ) * (2 * (d : ℤ)) =
            (x + (t : ℤ) * (2 * (d : ℤ))) + 2 * (d : ℤ) := by push_cast; ring
        rw [heq, hW_per, ih]
    let t : ℕ := Int.natAbs j
    have hnonneg : 0 ≤ j + (t : ℤ) * (d : ℤ) := by
      have ht : -j ≤ (t : ℤ) := by dsimp only [t]; omega
      have h1 : (t : ℤ) ≤ (t : ℤ) * (d : ℤ) := by nlinarith
      linarith
    let n : ℕ := (j + (t : ℤ) * (d : ℤ)).toNat
    have hn_eq : (n : ℤ) = j + (t : ℤ) * (d : ℤ) := Int.toNat_of_nonneg hnonneg
    have hne := hstep_nat n i₀ hi₀
    have heq0 : i₀ + 1 + 2 * (n : ℤ) = (2 * j + (i₀ + 1)) + (t : ℤ) * (2 * (d : ℤ)) := by
      rw [hn_eq]; ring
    rw [heq0, show 2 * j + (i₀ + 1) + (t : ℤ) * (2 * (d : ℤ)) + 1 =
        (2 * j + 1 + (i₀ + 1)) + (t : ℤ) * (2 * (d : ℤ)) by ring, hper_t, hper_t] at hne
    change W (2 * j + 1 + (i₀ + 1)) = !(W (2 * j + (i₀ + 1)))
    cases ha : W (2 * j + (i₀ + 1)) <;> cases hb : W (2 * j + 1 + (i₀ + 1)) <;>
      first | rfl | exact absurd (ha.trans hb.symm) hne
  let W' : ℤ → Bool := fun j => W₁ (2 * j)
  have hW₁_eq : W₁ = tmSub W' := by
    ext j
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h0 | h1
    · have hj : j = 2 * (j / 2) := by omega
      rw [hj, tmSub_two_mul]
    · have hj : j = 2 * (j / 2) + 1 := by omega
      rw [hj, tmSub_two_mul_add_one, hW₁_pair]
  have hW'_anti : wordShift W' (2 ^ k : ℤ) = wordComp W' := by
    apply tmSub_injective
    rw [← wordShift_tmSub, tmSub_wordComp, ← hW₁_eq]
    have hpow : 2 * (2 ^ k : ℤ) = (d : ℤ) := by dsimp only [d]; rw [pow_succ']; push_cast; ring
    rw [hpow]
    ext i
    change W (i + (d : ℤ) + (i₀ + 1)) = !(W (i + (i₀ + 1)))
    rw [show i + (d : ℤ) + (i₀ + 1) = (i + (i₀ + 1)) + (d : ℤ) by ring, hW_anti]
  obtain ⟨j, -, hj0, hjlex⟩ := ih2 W' hW'_anti
  have hshift_eq : wordShift W (i₀ + 1 + 2 * (j : ℤ)) = tmSub (wordShift W' (j : ℤ)) := by
    rw [← wordShift_tmSub, ← hW₁_eq, wordShift_add]
  have hW0 : W (i₀ + 1 + 2 * (j : ℤ)) = false := by
    have h := congrFun hshift_eq 0
    unfold wordShift at h
    rw [zero_add, show (0 : ℤ) = 2 * 0 by rfl, tmSub_two_mul] at h
    exact h.trans hj0
  have hge : rayLexLe (tmWord (k + 1)) (wordShift W (i₀ + 1 + 2 * (j : ℤ))) := by
    rw [tmWord_succ, hshift_eq]
    exact rayLexLe_tmSub hjlex
  exact not_rayLexLe_iff.2 (hLt _ hW0) hge

end TMProof

open TMProof

/-- **Lemma 6.1** (`lem:tm-lex`): lexicographic extremality of `U_k = tmWord k` among
anti-periodic bi-infinite words. -/
theorem lem_tm_lex : stmt_lem_tm_lex := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro j hj0
      have h0 : j % 2 ≠ 1 := by
        unfold wordShift at hj0
        rw [zero_add, tmWord_zero] at hj0
        intro h; rw [h] at hj0; exact Bool.noConfusion hj0
      have heven : j % 2 = 0 := by omega
      left
      intro n
      unfold wordShift
      rw [tmWord_zero, tmWord_zero]
      have hmod : ((n : ℤ) + j) % 2 = (n : ℤ) % 2 := by omega
      rw [hmod]
    · intro W hanti
      have hW1 : ∀ i : ℤ, W (i + 1) = !(W i) := fun i => congrFun hanti i
      have hper2 : ∀ n : ℕ, W (n : ℤ) = if n % 2 = 0 then W 0 else !(W 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_add, Nat.cast_one, hW1, ih]
          rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · have h1' : (n + 1) % 2 = 1 := by omega
            simp [h0, h1']
          · have h0' : (n + 1) % 2 = 0 := by omega
            simp [h0', h1]
      cases hW0 : W 0
      · refine ⟨0, by norm_num, by unfold wordShift; simpa only [Nat.cast_zero, add_zero], Or.inl fun n => ?_⟩
        unfold wordShift
        rw [Nat.cast_zero, add_zero, hper2 n, hW0, tmWord_zero]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · have : (n : ℤ) % 2 = 0 := by omega
          simp [h0, this]
        · have : (n : ℤ) % 2 = 1 := by omega
          simp [h1, this]
      · refine ⟨1, by norm_num, ?_, Or.inl fun n => ?_⟩
        · unfold wordShift
          have h := hW1 0
          rw [zero_add, hW0, Bool.not_true] at h
          simpa only [Nat.cast_one, zero_add] using h
        · unfold wordShift
          rw [Nat.cast_one, hW1, hper2 n, hW0, tmWord_zero]
          rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · have : (n : ℤ) % 2 = 0 := by omega
            simp [h0, this]
          · have : (n : ℤ) % 2 = 1 := by omega
            simp [h1, this]
  | succ k ih =>
    exact ⟨tm_lex_part1_step ih.1, tm_lex_part2_step ih.2⟩

end GoodBox
