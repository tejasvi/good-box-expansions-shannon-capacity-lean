import GoodBox.BPZGapsPart1
import GoodBox.BPZMain

/-!
# `[BPZ25, Theorem 1.7]` comparison gap theorems (Part 2 and main assembly)

Proves Part 2 (`part2_nat`) via cutoff to the 23 tuples with `k * b^(n-1) + s = 6`, `2 ≤ n ≤ 4`,
and assembles `GoodBox.bpz_thm17_gaps : GoodBox.stmt_bpz_thm17_gaps`.
-/

namespace GoodBox

namespace BPZGapsProof

/-! ### Part 2: Global comparison at `13/2` against `245^{1/3} < 247^{1/3}` -/

/-- Kernel-decided verification on the tuples with `k * b^(n-1) + s = 6`, `2 ≤ n ≤ 4`,
`1 ≤ k, b ≤ 6`, `1 ≤ r ≤ b`, and `2 * numP ≤ 13 * numQ`. -/
private theorem part2_c6_finite :
    ∀ (n : Fin 5) (k : Fin 7) (b : Fin 7) (r : Fin 7),
      2 ≤ n.1 → 1 ≤ k.1 → 1 ≤ b.1 → 1 ≤ r.1 → r.1 ≤ b.1 →
      k.1 * b.1 ^ (n.1 - 1) ≤ 6 →
      let s := 6 - k.1 * b.1 ^ (n.1 - 1)
      2 * bpz17NumP n.1 k.1 b.1 r.1 s ≤ 13 * bpz17NumQ n.1 k.1 b.1 r.1 s →
      (bpz17NumP n.1 k.1 b.1 r.1 s) ^ 3 ≤ 245 ^ n.1 * (bpz17Den n.1 k.1 b.1 r.1) ^ 3 := by
  decide

/-- Global integer inequality for Part 2: every `[BPZ25, Theorem 1.7]` tuple with
`2 * numP ≤ 13 * numQ` satisfies `numP ^ 3 ≤ 245 ^ n * den ^ 3`. -/
theorem part2_nat {n k b r s : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 1 ≤ b) (hr : r ≤ b)
    (hle : 2 * bpz17NumP n k b r s ≤ 13 * bpz17NumQ n k b r s) :
    (bpz17NumP n k b r s) ^ 3 ≤ 245 ^ n * (bpz17Den n k b r) ^ 3 := by
  by_cases h6 : bpz17NumP n k b r s ≤ 6 ^ n * bpz17Den n k b r
  · calc (bpz17NumP n k b r s) ^ 3
        ≤ (6 ^ n * bpz17Den n k b r) ^ 3 := Nat.pow_le_pow_left h6 3
      _ = (6 ^ 3) ^ n * (bpz17Den n k b r) ^ 3 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 3]
      _ = 216 ^ n * (bpz17Den n k b r) ^ 3 := by norm_num
      _ ≤ 245 ^ n * (bpz17Den n k b r) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) n)
  · have hn2 : 2 ≤ n := by
      by_contra hn1
      have hne : n = 1 := by omega
      subst hne
      rw [numP_n1] at hle h6
      rw [numQ_n1] at hle
      have hden : 0 < bpz17Den 1 k b r := den_pos hk hb
      have h1 : 2 * (k + s) ≤ 13 := by
        have : 2 * (k + s) * bpz17Den 1 k b r ≤ 13 * bpz17Den 1 k b r := by
          linarith [show 2 * ((k + s) * bpz17Den 1 k b r) = 2 * (k + s) * bpz17Den 1 k b r by ring]
        exact Nat.le_of_mul_le_mul_right this hden
      have hks : k + s ≤ 6 := by omega
      exact h6 (by rw [pow_one]; exact Nat.mul_le_mul_right _ hks)
    set a := bpz17A n k b r s
    set c := k * b ^ (n - 1) + s
    have ha_eq : a = c * b + r := a_eq_mul_add (by omega)
    have ha_gt : 6 * b < a := by
      by_contra ha_le
      have hsb : s * b ≤ 6 * b := by dsimp only [a, bpz17A] at ha_le; omega
      have hs6 : s ≤ 6 := Nat.le_of_mul_le_mul_right hsb hb
      exact h6 (numP_le_pow_mul_den_of_a_le (by omega) hs6)
    have hdiff_le :
        (k : ℤ) * (a : ℤ) ^ (n - 1) * (2 * (a : ℤ) - 13 * (b : ℤ)) ≤
          (r : ℤ) * (s : ℤ) ^ (n - 1) * (13 - 2 * (s : ℤ)) := by
      have hleZ : (2 : ℤ) * (bpz17NumP n k b r s : ℤ) -
          (13 : ℤ) * (bpz17NumQ n k b r s : ℤ) ≤ 0 := by
        have : (2 : ℤ) * (bpz17NumP n k b r s : ℤ) ≤ (13 : ℤ) * (bpz17NumQ n k b r s : ℤ) := by
          exact_mod_cast hle
        linarith
      have hd := diff_eq_of_ge_two (N := 13) (D := 2) (k := k) (b := b) (r := r) (s := s) hn2
      norm_num at hd
      linarith
    have hs_le6 : s ≤ 6 := by
      by_contra hs7
      have hkb1 : 1 ≤ k * b ^ (n - 1) := Nat.mul_pos hk (pow_pos hb (n - 1))
      have ha8 : 8 * b ≤ a := by
        have : 8 * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
        omega
      have hLHS_pos : 0 < (k : ℤ) * (a : ℤ) ^ (n - 1) * (2 * (a : ℤ) - 13 * (b : ℤ)) := by
        have ha_pos' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast a_pos (r := r) (s := s) hk hb
        have hk_pos' : (0 : ℤ) < (k : ℤ) := by omega
        have hsub : (0 : ℤ) < 2 * (a : ℤ) - 13 * (b : ℤ) := by
          have : 13 * b < 2 * a := by omega
          have : (13 : ℤ) * (b : ℤ) < 2 * (a : ℤ) := by exact_mod_cast this
          linarith
        exact mul_pos (mul_pos hk_pos' (pow_pos ha_pos' _)) hsub
      have hRHS_nonpos : (r : ℤ) * (s : ℤ) ^ (n - 1) * (13 - 2 * (s : ℤ)) ≤ 0 := by
        have hsub : (13 : ℤ) - 2 * (s : ℤ) ≤ 0 := by omega
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
      linarith
    have hc_ge6 : 6 ≤ c := by
      by_contra hc5
      have : a ≤ 6 * b := by
        rw [ha_eq]
        have h1 : (c + 1) * b ≤ 6 * b := Nat.mul_le_mul_right b (by omega)
        have h2 : c * b + r ≤ (c + 1) * b := by
          calc c * b + r ≤ c * b + b := Nat.add_le_add_left hr _
            _ = (c + 1) * b := by ring
        omega
      omega
    -- Rule out `c ≥ 7` using `2 * a - 13 * b ≥ b + 2 * r ≥ 3 * r` and `s * (13 - 2 * s) ≤ 21`.
    have hc_eq6 : c = 6 := by
      by_contra hcne
      have hc7 : 7 ≤ c := by omega
      have ha7b : 7 * b + r ≤ a := by
        rw [ha_eq]
        have : 7 * b ≤ c * b := Nat.mul_le_mul_right b hc7
        omega
      have hLHS_pos : 0 < (k : ℤ) * (a : ℤ) ^ (n - 1) * (2 * (a : ℤ) - 13 * (b : ℤ)) := by
        have ha_pos' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast a_pos (r := r) (s := s) hk hb
        have hk_pos' : (0 : ℤ) < (k : ℤ) := by omega
        have hsub : (0 : ℤ) < 2 * (a : ℤ) - 13 * (b : ℤ) := by
          have : 13 * b < 2 * a := by omega
          have : (13 : ℤ) * (b : ℤ) < 2 * (a : ℤ) := by exact_mod_cast this
          linarith
        exact mul_pos (mul_pos hk_pos' (pow_pos ha_pos' _)) hsub
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul, zero_mul] at hdiff_le
        linarith
      have hs1 : 1 ≤ s := by
        by_contra hs0
        have : s = 0 := by omega
        rw [this, Nat.cast_zero, zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul] at hdiff_le
        linarith
      have h2a_ge : (3 : ℤ) * (r : ℤ) ≤ 2 * (a : ℤ) - 13 * (b : ℤ) := by
        have : 13 * b + 3 * r ≤ 2 * a := by omega
        have : (13 : ℤ) * (b : ℤ) + 3 * (r : ℤ) ≤ 2 * (a : ℤ) := by exact_mod_cast this
        linarith
      have ha_pow : (s : ℤ) ^ (n - 2) * (7 * (b : ℤ)) ≤ (a : ℤ) ^ (n - 1) := by
        have hsa : (s : ℤ) ≤ (a : ℤ) := by
          have : s ≤ a := by omega
          exact_mod_cast this
        have ha7Z : 7 * (b : ℤ) ≤ (a : ℤ) := by
          have : 7 * b ≤ a := by omega
          exact_mod_cast this
        have h1 : (a : ℤ) ^ (n - 1) = (a : ℤ) ^ (n - 2) * (a : ℤ) := by
          rw [← pow_succ]; congr 1; omega
        rw [h1]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hsa _) ha7Z (by positivity) (by positivity)
      have hspow : (s : ℤ) ^ (n - 1) = (s : ℤ) ^ (n - 2) * (s : ℤ) := by
        rw [← pow_succ]; congr 1; omega
      have h21 : (21 * (k : ℤ) * (b : ℤ)) * ((r : ℤ) * (s : ℤ) ^ (n - 2)) ≤
          ((s : ℤ) * (13 - 2 * (s : ℤ))) * ((r : ℤ) * (s : ℤ) ^ (n - 2)) := by
        calc (21 * (k : ℤ) * (b : ℤ)) * ((r : ℤ) * (s : ℤ) ^ (n - 2))
            = (k : ℤ) * ((s : ℤ) ^ (n - 2) * (7 * (b : ℤ))) * (3 * (r : ℤ)) := by ring
          _ ≤ (k : ℤ) * (a : ℤ) ^ (n - 1) * (2 * (a : ℤ) - 13 * (b : ℤ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by positivity)) h2a_ge
                (by positivity) (by positivity)
          _ ≤ (r : ℤ) * (s : ℤ) ^ (n - 1) * (13 - 2 * (s : ℤ)) := hdiff_le
          _ = ((s : ℤ) * (13 - 2 * (s : ℤ))) * ((r : ℤ) * (s : ℤ) ^ (n - 2)) := by rw [hspow]; ring
      have hfac_pos : (0 : ℤ) < (r : ℤ) * (s : ℤ) ^ (n - 2) :=
        mul_pos (by omega) (pow_pos (by omega) _)
      have h21' : 21 * (k : ℤ) * (b : ℤ) ≤ (s : ℤ) * (13 - 2 * (s : ℤ)) :=
        le_of_mul_le_mul_right h21 hfac_pos
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
      have hkb1 : (1 : ℤ) ≤ (k : ℤ) * (b : ℤ) := by
        have : 1 ≤ k * b := Nat.mul_pos hk hb
        exact_mod_cast this
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at h21'; linarith
      · norm_num at h21'; linarith
      · have hkb_le1 : k * b ≤ 1 := by
          have : (k : ℤ) * (b : ℤ) ≤ 1 := by norm_num at h21'; linarith
          exact_mod_cast this
        have hk1 : k = 1 := by
          have : k * 1 ≤ k * b := Nat.mul_le_mul_left k hb
          omega
        have hb1 : b = 1 := by
          have : 1 * b ≤ k * b := Nat.mul_le_mul_right b hk
          omega
        subst hk1 hb1
        simp [c] at hc7
      · norm_num at h21'; linarith
      · norm_num at h21'; linarith
      · norm_num at h21'; linarith
    -- Now `c = 6`: deduce `1 ≤ r ≤ b ≤ 6`, `1 ≤ k ≤ 6`, `2 ≤ n ≤ 4`, and apply `part2_c6_finite`.
    have hr1 : 1 ≤ r := by rw [ha_eq, hc_eq6] at ha_gt; omega
    have hkb_le6 : k * b ^ (n - 1) ≤ 6 := by omega
    have hs_eq : s = 6 - k * b ^ (n - 1) := by omega
    have hk_le6 : k ≤ 6 := by
      have h1 : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ hb
      have : k * 1 ≤ k * b ^ (n - 1) := Nat.mul_le_mul_left k h1
      omega
    have hb_le6 : b ≤ 6 := by
      have h1 : b ^ 1 ≤ b ^ (n - 1) := Nat.pow_le_pow_right hb (by omega)
      rw [pow_one] at h1
      have : 1 * b ≤ k * b ^ (n - 1) := Nat.mul_le_mul hk h1
      omega
    have hn_le4 : n ≤ 4 := by
      by_contra hn5
      have hn5' : 5 ≤ n := by omega
      by_cases hb1 : b = 1
      · subst hb1
        have hr_eq1 : r = 1 := by omega
        subst hr_eq1
        have ha7 : a = 7 := by rw [ha_eq, hc_eq6]
        have hks : k + s = 6 := by simpa [c] using hc_eq6
        have hdiff7 : (k : ℤ) * (7 : ℤ) ^ (n - 1) ≤ (s : ℤ) ^ (n - 1) * (13 - 2 * (s : ℤ)) := by
          rw [ha7] at hdiff_le
          norm_num at hdiff_le
          linarith
        have h7pow : (7 : ℤ) ^ (n - 1) = 2401 * (7 : ℤ) ^ (n - 5) := by
          have h : (7 : ℤ) ^ (n - 1) = (7 : ℤ) ^ 4 * (7 : ℤ) ^ (n - 5) := by
            rw [← pow_add]; congr 1; omega
          rw [h]; norm_num
        have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num at hdiff7
          rw [zero_pow (by omega : n - 1 ≠ 0), zero_mul] at hdiff7
          have : (0 : ℤ) < (k : ℤ) * (7 : ℤ) ^ (n - 1) := by positivity
          linarith
        · have hk5 : k = 5 := by omega
          rw [hk5, h7pow] at hdiff7
          have h1 : (1 : ℤ) ≤ (7 : ℤ) ^ (n - 5) := one_le_pow₀ (by norm_num)
          norm_num at hdiff7; linarith
        · have hk4 : k = 4 := by omega
          rw [hk4, h7pow] at hdiff7
          norm_num at hdiff7
          have hsp : (2 : ℤ) ^ (n - 1) = 16 * (2 : ℤ) ^ (n - 5) := by
            have h : (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ 4 * (2 : ℤ) ^ (n - 5) := by
              rw [← pow_add]; congr 1; omega
            rw [h]; norm_num
          rw [hsp] at hdiff7
          have hpow_le : (2 : ℤ) ^ (n - 5) ≤ (7 : ℤ) ^ (n - 5) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 5) := one_le_pow₀ (by norm_num)
          linarith
        · have hk3 : k = 3 := by omega
          rw [hk3, h7pow] at hdiff7
          norm_num at hdiff7
          have hsp : (3 : ℤ) ^ (n - 1) = 81 * (3 : ℤ) ^ (n - 5) := by
            have h : (3 : ℤ) ^ (n - 1) = (3 : ℤ) ^ 4 * (3 : ℤ) ^ (n - 5) := by
              rw [← pow_add]; congr 1; omega
            rw [h]; norm_num
          rw [hsp] at hdiff7
          have hpow_le : (3 : ℤ) ^ (n - 5) ≤ (7 : ℤ) ^ (n - 5) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hpow_pos : (1 : ℤ) ≤ (3 : ℤ) ^ (n - 5) := one_le_pow₀ (by norm_num)
          linarith
        · have hk2 : k = 2 := by omega
          rw [hk2, h7pow] at hdiff7
          norm_num at hdiff7
          have hsp : (4 : ℤ) ^ (n - 1) = 256 * (4 : ℤ) ^ (n - 5) := by
            have h : (4 : ℤ) ^ (n - 1) = (4 : ℤ) ^ 4 * (4 : ℤ) ^ (n - 5) := by
              rw [← pow_add]; congr 1; omega
            rw [h]; norm_num
          rw [hsp] at hdiff7
          have hpow_le : (4 : ℤ) ^ (n - 5) ≤ (7 : ℤ) ^ (n - 5) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hpow_pos : (1 : ℤ) ≤ (4 : ℤ) ^ (n - 5) := one_le_pow₀ (by norm_num)
          linarith
        · have hk1 : k = 1 := by omega
          rw [hk1, h7pow] at hdiff7
          norm_num at hdiff7
          have hsp : (5 : ℤ) ^ (n - 1) = 625 * (5 : ℤ) ^ (n - 5) := by
            have h : (5 : ℤ) ^ (n - 1) = (5 : ℤ) ^ 4 * (5 : ℤ) ^ (n - 5) := by
              rw [← pow_add]; congr 1; omega
            rw [h]; norm_num
          rw [hsp] at hdiff7
          have hpow_le : (5 : ℤ) ^ (n - 5) ≤ (7 : ℤ) ^ (n - 5) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hpow_pos : (1 : ℤ) ≤ (5 : ℤ) ^ (n - 5) := one_le_pow₀ (by norm_num)
          linarith
      · have hb2 : 2 ≤ b := by omega
        have h16 : 16 ≤ b ^ (n - 1) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ b ^ (n - 1) := Nat.pow_le_pow_left hb2 (n - 1)
        have h16' : 16 ≤ k * b ^ (n - 1) := by
          calc 16 = 1 * 16 := (one_mul 16).symm
            _ ≤ k * b ^ (n - 1) := Nat.mul_le_mul hk h16
        omega
    have hfin := part2_c6_finite ⟨n, by omega⟩ ⟨k, by omega⟩ ⟨b, by omega⟩ ⟨r, by omega⟩
      hn2 hk hb hr1 hr hkb_le6
    dsimp only at hfin
    rw [← hs_eq] at hfin
    exact hfin hle

end BPZGapsProof

/-! ### `[BPZ25, Theorem 1.7]` comparison theorems -/

/-- Comparison gaps of `[BPZ25, Theorem 1.7]` on `(2, 5/2)`, `(3, 13/4)`, `(4, 17/4)`, and global
superiority of our Corollary 5.3 bound `247^{1/3}` over all `[BPZ25, Theorem 1.7]` bounds at
`p/q ≤ 13/2` (global maximum `245^{1/3}`). -/
theorem bpz_thm17_gaps : stmt_bpz_thm17_gaps := by
  constructor
  · intro M δ hMδ n k b r s hn hk hb hr hlt
    have hden_pos : (0 : ℚ) < (bpz17Den n k b r : ℚ) := by
      exact_mod_cast BPZGapsProof.den_pos (n := n) (r := r) hk hb
    have hnumQ_pos : (0 : ℚ) < (bpz17NumQ n k b r s : ℚ) := by
      exact_mod_cast BPZGapsProof.numQ_pos (n := n) (r := r) (s := s) hk hb
    rw [div_le_iff₀ hden_pos]
    have hnat_goal : ∀ D : ℕ,
        ((M = 2 ∧ D = 2) ∨ (M = 3 ∧ D = 4) ∨ (M = 4 ∧ D = 4)) →
        (δ = 1 / (D : ℚ)) →
        (bpz17NumP n k b r s : ℚ) ≤ (M : ℚ) ^ n * (bpz17Den n k b r : ℚ) := by
      intro D hMD hδD
      have hD_pos : (0 : ℚ) < (D : ℚ) := by
        rcases hMD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have hlt_nat : D * bpz17NumP n k b r s < (M * D + 1) * bpz17NumQ n k b r s := by
        rw [hδD, div_lt_iff₀ hnumQ_pos] at hlt
        have h1 : (D : ℚ) * (bpz17NumP n k b r s : ℚ) <
            ((M * D + 1 : ℕ) : ℚ) * (bpz17NumQ n k b r s : ℚ) := by
          have h2 : ((M : ℚ) + 1 / (D : ℚ)) * (D : ℚ) = ((M * D + 1 : ℕ) : ℚ) := by
            push_cast; field_simp [hD_pos.ne']
          calc (D : ℚ) * (bpz17NumP n k b r s : ℚ)
              < (D : ℚ) * (((M : ℚ) + 1 / (D : ℚ)) * (bpz17NumQ n k b r s : ℚ)) :=
                mul_lt_mul_of_pos_left hlt hD_pos
            _ = (((M : ℚ) + 1 / (D : ℚ)) * (D : ℚ)) * (bpz17NumQ n k b r s : ℚ) := by ring
            _ = ((M * D + 1 : ℕ) : ℚ) * (bpz17NumQ n k b r s : ℚ) := by rw [h2]
        exact_mod_cast h1
      have hnat := BPZGapsProof.part1_nat hMD hn hk hb hr hlt_nat
      exact_mod_cast hnat
    rcases hMδ with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact hnat_goal 2 (Or.inl ⟨rfl, rfl⟩) (by norm_num)
    · exact hnat_goal 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by norm_num)
    · exact hnat_goal 4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by norm_num)
  · refine ⟨?_, fun n k b r s hn hk hb hr hle => ⟨?_, ?_⟩⟩
    · have hcor := (cor_bpz_conj 3 1 (by omega) (by omega)).2.2.2.2
      have hp : (bpzP 3 2 1 1 1).toNat = 247 := by decide
      have hq : (bpzQ 3 2 1 1 1).toNat = 38 := by decide
      rwa [hp, hq] at hcor
    · have hnumQ_pos : (0 : ℚ) < (bpz17NumQ n k b r s : ℚ) := by
        exact_mod_cast BPZGapsProof.numQ_pos (n := n) (r := r) (s := s) hk hb
      have hle_nat : 2 * bpz17NumP n k b r s ≤ 13 * bpz17NumQ n k b r s := by
        rw [div_le_iff₀ hnumQ_pos] at hle
        have h1 : (2 : ℚ) * (bpz17NumP n k b r s : ℚ) ≤
            (13 : ℚ) * (bpz17NumQ n k b r s : ℚ) := by linarith
        exact_mod_cast h1
      have hnat := BPZGapsProof.part2_nat hn hk hb hr hle_nat
      have hden_pos : (0 : ℝ) < (bpz17Den n k b r : ℝ) := by
        exact_mod_cast BPZGapsProof.den_pos (n := n) (r := r) hk hb
      set x : ℝ := (bpz17NumP n k b r s : ℝ) / (bpz17Den n k b r : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx3 : x ^ (3 : ℕ) ≤ (245 : ℝ) ^ n := by
        dsimp only [x]
        rw [div_pow, div_le_iff₀ (pow_pos hden_pos 3)]
        exact_mod_cast hnat
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpow := Real.rpow_le_rpow (pow_nonneg hx0 3) hx3
        (show (0 : ℝ) ≤ (1 : ℝ) / (3 * (n : ℝ)) by positivity)
      have hlhs : (x ^ (3 : ℕ)) ^ ((1 : ℝ) / (3 * (n : ℝ))) = x ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
        congr 1
        push_cast
        field_simp [hnR.ne']
      have hrhs : ((245 : ℝ) ^ n) ^ ((1 : ℝ) / (3 * (n : ℝ))) = (245 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        field_simp [hnR.ne']
      rwa [hlhs, hrhs] at hpow
    · exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)

end GoodBox
