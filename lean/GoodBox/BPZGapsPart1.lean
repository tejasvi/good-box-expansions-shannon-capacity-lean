import GoodBox.Spec3

/-!
# `[BPZ25, Theorem 1.7]` comparison gap lemmas (Part 1)

Common algebraic identities for the `[BPZ25, Theorem 1.7]` parameters `(den, a, numP, numQ)` and
the proof of Part 1 (`part1_nat`): for `(M, D) ∈ {(2, 2), (3, 4), (4, 4)}`, no parameter tuple
with `D * numP < (M * D + 1) * numQ` achieves `numP > M^n * den`.
-/

namespace GoodBox

namespace BPZGapsProof

/-! ### Common algebraic identities and positivity lemmas -/

theorem den_pos {n k b r : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) : 0 < bpz17Den n k b r := by
  unfold bpz17Den
  have h1 : 1 ≤ k * b ^ n := Nat.mul_pos hk (pow_pos hb n)
  omega

theorem a_pos {n k b r s : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) : 0 < bpz17A n k b r s := by
  unfold bpz17A
  have h1 : 1 ≤ k * b ^ n := Nat.mul_pos hk (pow_pos hb n)
  omega

theorem numQ_pos {n k b r s : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) : 0 < bpz17NumQ n k b r s := by
  unfold bpz17NumQ
  have ha : 0 < bpz17A n k b r s := a_pos hk hb
  have h1 : 0 < k * b * (bpz17A n k b r s) ^ (n - 1) :=
    Nat.mul_pos (Nat.mul_pos hk hb) (pow_pos ha (n - 1))
  omega

theorem a_eq_mul_add {n k b r s : ℕ} (hn : 1 ≤ n) :
    bpz17A n k b r s = (k * b ^ (n - 1) + s) * b + r := by
  unfold bpz17A
  have h : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [h]
  ring

theorem numP_n1 (k b r s : ℕ) :
    bpz17NumP 1 k b r s = (k + s) * bpz17Den 1 k b r := by
  unfold bpz17NumP bpz17A bpz17Den
  ring

theorem numQ_n1 (k b r s : ℕ) :
    bpz17NumQ 1 k b r s = bpz17Den 1 k b r := by
  unfold bpz17NumQ bpz17Den
  ring

/-- If `a ≤ M * b` and `s ≤ M`, then `numP ≤ M ^ n * den`. -/
theorem numP_le_pow_mul_den_of_a_le {M n k b r s : ℕ} (ha : bpz17A n k b r s ≤ M * b)
    (hs : s ≤ M) : bpz17NumP n k b r s ≤ M ^ n * bpz17Den n k b r := by
  unfold bpz17NumP bpz17Den
  have h1 : s ^ n * r ≤ M ^ n * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_left hs n)
  have h2 : k * (bpz17A n k b r s) ^ n ≤ k * (M * b) ^ n :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left ha n)
  have h3 : k * (M * b) ^ n = M ^ n * (k * b ^ n) := by rw [mul_pow]; ring
  calc s ^ n * r + k * (bpz17A n k b r s) ^ n
      ≤ M ^ n * r + k * (M * b) ^ n := Nat.add_le_add h1 h2
    _ = M ^ n * (r + k * b ^ n) := by rw [h3]; ring

/-- Key cleared-denominator identity for `D * numP - N * numQ` when `n ≥ 2`. -/
theorem diff_eq_of_ge_two {N D n k b r s : ℕ} (hn : 2 ≤ n) :
    (D : ℤ) * (bpz17NumP n k b r s : ℤ) - (N : ℤ) * (bpz17NumQ n k b r s : ℤ) =
      (k : ℤ) * (bpz17A n k b r s : ℤ) ^ (n - 1) *
          ((D : ℤ) * (bpz17A n k b r s : ℤ) - (N : ℤ) * (b : ℤ)) -
        (r : ℤ) * (s : ℤ) ^ (n - 1) * ((N : ℤ) - (D : ℤ) * (s : ℤ)) := by
  unfold bpz17NumP bpz17NumQ
  have hpow_a : (bpz17A n k b r s : ℤ) ^ n =
      (bpz17A n k b r s : ℤ) ^ (n - 1) * (bpz17A n k b r s : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  have hpow_s : (s : ℤ) ^ n = (s : ℤ) ^ (n - 1) * (s : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  push_cast
  rw [hpow_a, hpow_s]
  ring

/-! ### Part 1: Gaps on `(2, 5/2)`, `(3, 13/4)`, and `(4, 17/4)` -/

/-- When `n ≥ 2` and `(M, D) ∈ {(2, 2), (3, 4), (4, 4)}`, no tuple with `bpz17A > M * b` can
satisfy `D * numP < (M * D + 1) * numQ`. -/
theorem part1_impossible_of_a_gt {M D n k b r s : ℕ}
    (hMD_case : (M = 2 ∧ D = 2) ∨ (M = 3 ∧ D = 4) ∨ (M = 4 ∧ D = 4))
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hb : 1 ≤ b) (hr : r ≤ b)
    (ha_gt : M * b < bpz17A n k b r s)
    (hlt : D * bpz17NumP n k b r s < (M * D + 1) * bpz17NumQ n k b r s) : False := by
  have hMD : M ≤ D := by rcases hMD_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hM4 : M ≤ 4 := by rcases hMD_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hDpos : 2 ≤ D := by rcases hMD_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  set a := bpz17A n k b r s
  set c := k * b ^ (n - 1) + s
  have ha_eq : a = c * b + r := a_eq_mul_add (by omega)
  have hdiff_lt :
      (k : ℤ) * (a : ℤ) ^ (n - 1) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) <
        (r : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) := by
    have hltZ : (D : ℤ) * (bpz17NumP n k b r s : ℤ) -
        ((M * D + 1 : ℕ) : ℤ) * (bpz17NumQ n k b r s : ℤ) < 0 := by
      have : (D : ℤ) * (bpz17NumP n k b r s : ℤ) <
          ((M * D + 1 : ℕ) : ℤ) * (bpz17NumQ n k b r s : ℤ) := by exact_mod_cast hlt
      linarith
    rw [diff_eq_of_ge_two hn] at hltZ
    linarith
  have hs_le : s ≤ M := by
    by_contra hs_gt
    have hs1 : M + 1 ≤ s := by omega
    have hkb1 : 1 ≤ k * b ^ (n - 1) := Nat.mul_pos hk (pow_pos hb (n - 1))
    have hc2 : M + 2 ≤ c := by omega
    have ha_big : (M + 2) * b ≤ a := by
      have h1 : (M + 2) * b ≤ c * b := Nat.mul_le_mul_right b hc2
      omega
    have hD_ge : ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) < (D : ℤ) * (a : ℤ) := by
      have h1 : (M * D + 1) * b < D * a := by
        have h2 : D * ((M + 2) * b) ≤ D * a := Nat.mul_le_mul_left D ha_big
        have h3 : (M * D + 1) * b < D * ((M + 2) * b) := by
          have : M * D + 1 < D * (M + 2) := by
            have : D * (M + 2) = M * D + 2 * D := by ring
            omega
          calc (M * D + 1) * b < D * (M + 2) * b := Nat.mul_lt_mul_of_pos_right this hb
            _ = D * ((M + 2) * b) := by ring
        omega
      exact_mod_cast h1
    have hLHS_pos : 0 < (k : ℤ) * (a : ℤ) ^ (n - 1) *
        ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by
      have ha_pos' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast a_pos (r := r) (s := s) hk hb
      have hk_pos' : (0 : ℤ) < (k : ℤ) := by omega
      exact mul_pos (mul_pos hk_pos' (pow_pos ha_pos' _)) (by linarith)
    have hRHS_nonpos : (r : ℤ) * (s : ℤ) ^ (n - 1) *
        (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) ≤ 0 := by
      have hsub : ((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ) ≤ 0 := by
        have h1 : M * D + 1 ≤ D * s := by
          calc M * D + 1 ≤ M * D + D := by omega
            _ = D * (M + 1) := by ring
            _ ≤ D * s := Nat.mul_le_mul_left D hs1
        have h1Z : ((M * D + 1 : ℕ) : ℤ) ≤ (D : ℤ) * (s : ℤ) := by exact_mod_cast h1
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
    linarith
  have hc_ge : M ≤ c := by
    by_contra hlt_c
    have hc1 : c + 1 ≤ M := by omega
    have : a ≤ M * b := by
      rw [ha_eq]
      have h1 : (c + 1) * b ≤ M * b := Nat.mul_le_mul_right b hc1
      have h2 : c * b + r ≤ (c + 1) * b := by
        calc c * b + r ≤ c * b + b := Nat.add_le_add_left hr _
          _ = (c + 1) * b := by ring
      omega
    omega
  rcases eq_or_lt_of_le hc_ge with hc_eq | hc_gt
  · -- Case `c = M`: `r ≥ 1`, `b ≤ M ≤ D`, and `D * a ≥ (M * D + 1) * b`.
    have hr1 : 1 ≤ r := by rw [ha_eq, ← hc_eq] at ha_gt; omega
    have hbn1 : b ≤ k * b ^ (n - 1) := by
      have h1 : b ^ 1 ≤ b ^ (n - 1) := Nat.pow_le_pow_right hb (by omega)
      rw [pow_one] at h1
      calc b ≤ b ^ (n - 1) := h1
        _ = 1 * b ^ (n - 1) := (one_mul _).symm
        _ ≤ k * b ^ (n - 1) := Nat.mul_le_mul_right _ hk
    have hDr : b ≤ D * r := by
      calc b ≤ k * b ^ (n - 1) := hbn1
        _ ≤ M := by omega
        _ ≤ D := hMD
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * r := Nat.mul_le_mul_left D hr1
    have hDa_nat : (M * D + 1) * b ≤ D * a := by
      rw [ha_eq, ← hc_eq, mul_add, add_mul, one_mul]
      have h1 : M * D * b = D * (M * b) := by ring
      rw [h1]
      exact Nat.add_le_add_left hDr _
    have hLHS_nonneg : 0 ≤ (k : ℤ) * (a : ℤ) ^ (n - 1) *
        ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by
      have hge : ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) ≤ (D : ℤ) * (a : ℤ) := by exact_mod_cast hDa_nat
      exact mul_nonneg (by positivity) (by linarith)
    by_cases hs0 : s = 0
    · have hRHS0 : (r : ℤ) * (s : ℤ) ^ (n - 1) *
          (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) = 0 := by
        rw [hs0, Nat.cast_zero, zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul]
      linarith
    · -- Since `s ≥ 1` and `k * b^(n-1) = M - s ≤ 3`, we get `b^(n-1) = b` and `k * b = M - s`.
      have hkb_le3 : k * b ^ (n - 1) ≤ 3 := by omega
      have hbn_eq : b ^ (n - 1) = b := by
        by_cases hb1 : b = 1
        · subst hb1; simp
        · have hb2 : 2 ≤ b := by omega
          have hn2 : n = 2 := by
            by_contra hn3
            have hge4 : 4 ≤ b ^ (n - 1) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                _ ≤ b ^ (n - 1) := Nat.pow_le_pow_left hb2 (n - 1)
            have hge4' : 4 ≤ k * b ^ (n - 1) := by
              calc 4 = 1 * 4 := (one_mul 4).symm
                _ ≤ k * b ^ (n - 1) := Nat.mul_le_mul hk hge4
            omega
          rw [hn2]; simp
      have hkb_eq : k * b + s = M := by rw [← hbn_eq]; exact hc_eq.symm
      have ha_pow : (s : ℤ) ^ (n - 2) * (a : ℤ) ≤ (a : ℤ) ^ (n - 1) := by
        have hsa : (s : ℤ) ≤ (a : ℤ) := by
          have : s ≤ a := by
            calc s ≤ M := hs_le
              _ = M * 1 := (mul_one M).symm
              _ ≤ M * b := Nat.mul_le_mul_left M hb
              _ ≤ a := by omega
          exact_mod_cast this
        have h1 : (a : ℤ) ^ (n - 1) = (a : ℤ) ^ (n - 2) * (a : ℤ) := by
          rw [← pow_succ]; congr 1; omega
        rw [h1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsa _) (by positivity)
      have h2_ge : (r : ℤ) * (s : ℤ) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) ≤
          (k : ℤ) * (a : ℤ) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by
        have haZ : (a : ℤ) = (M : ℤ) * (b : ℤ) + (r : ℤ) := by
          have : a = M * b + r := by rw [ha_eq, ← hc_eq]
          exact_mod_cast this
        have hsZ : (s : ℤ) = (M : ℤ) - (k : ℤ) * (b : ℤ) := by
          have : (k : ℤ) * (b : ℤ) + (s : ℤ) = (M : ℤ) := by exact_mod_cast hkb_eq
          linarith
        have hfact :
            (k : ℤ) * (a : ℤ) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) -
              (r : ℤ) * (s : ℤ) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) =
              ((k : ℤ) * (b : ℤ) ^ 2 + (r : ℤ)) * ((k : ℤ) * (D : ℤ) * (r : ℤ) - (M : ℤ)) := by
          rw [haZ, hsZ]; push_cast; ring
        have hpos1 : (0 : ℤ) ≤ (k : ℤ) * (b : ℤ) ^ 2 + (r : ℤ) := by positivity
        have hpos2 : (0 : ℤ) ≤ (k : ℤ) * (D : ℤ) * (r : ℤ) - (M : ℤ) := by
          have h1 : M ≤ k * D * r := by
            calc M ≤ D := hMD
              _ = 1 * D * 1 := by ring
              _ ≤ k * D * r := Nat.mul_le_mul (Nat.mul_le_mul_right D hk) hr1
          have h1Z : (M : ℤ) ≤ (k : ℤ) * (D : ℤ) * (r : ℤ) := by exact_mod_cast h1
          linarith
        linarith [mul_nonneg hpos1 hpos2]
      have hge_all : (r : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) ≤
          (k : ℤ) * (a : ℤ) ^ (n - 1) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by
        have hspow : (s : ℤ) ^ (n - 1) = (s : ℤ) ^ (n - 2) * (s : ℤ) := by
          rw [← pow_succ]; congr 1; omega
        have hDa_ge : (0 : ℤ) ≤ (D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) := by
          have : ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) ≤ (D : ℤ) * (a : ℤ) := by exact_mod_cast hDa_nat
          linarith
        calc (r : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ))
            = (s : ℤ) ^ (n - 2) *
                ((r : ℤ) * (s : ℤ) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ))) := by
              rw [hspow]; ring
          _ ≤ (s : ℤ) ^ (n - 2) *
                ((k : ℤ) * (a : ℤ) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ))) :=
              mul_le_mul_of_nonneg_left h2_ge (by positivity)
          _ = (k : ℤ) * ((s : ℤ) ^ (n - 2) * (a : ℤ)) *
                ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by ring
          _ ≤ (k : ℤ) * (a : ℤ) ^ (n - 1) *
                ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow (by positivity)) hDa_ge
      linarith
  · -- Case `c ≥ M + 1`: `a ≥ (M + 1) * b` and `D * a - (M * D + 1) * b ≥ (D - 1) * b`.
    have hc1 : M + 1 ≤ c := by omega
    have ha_ge : (M + 1) * b ≤ a := by
      rw [ha_eq]
      have : (M + 1) * b ≤ c * b := Nat.mul_le_mul_right b hc1
      omega
    have hDa_ge : ((D - 1 : ℕ) : ℤ) * (b : ℤ) ≤
        (D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) := by
      have h1 : (D - 1) * b + (M * D + 1) * b ≤ D * a := by
        have h2 : D * ((M + 1) * b) ≤ D * a := Nat.mul_le_mul_left D ha_ge
        have h3 : (D - 1) * b + (M * D + 1) * b = D * ((M + 1) * b) := by
          have : (D - 1) + (M * D + 1) = D * (M + 1) := by
            have : D * (M + 1) = M * D + D := by ring
            omega
          calc (D - 1) * b + (M * D + 1) * b = ((D - 1) + (M * D + 1)) * b := by ring
            _ = D * (M + 1) * b := by rw [this]
            _ = D * ((M + 1) * b) := by ring
        omega
      have h1Z : ((D - 1 : ℕ) : ℤ) * (b : ℤ) + ((M * D + 1 : ℕ) : ℤ) * (b : ℤ) ≤
          (D : ℤ) * (a : ℤ) := by exact_mod_cast h1
      linarith
    have ha_pow : (s : ℤ) ^ (n - 2) * ((M + 1 : ℕ) : ℤ) * (b : ℤ) ≤ (a : ℤ) ^ (n - 1) := by
      have hsa : (s : ℤ) ≤ (a : ℤ) := by
        have : s ≤ a := by
          calc s ≤ M := hs_le
            _ = M * 1 := (mul_one M).symm
            _ ≤ M * b := Nat.mul_le_mul_left M hb
            _ ≤ a := by omega
        exact_mod_cast this
      have ha_geZ : ((M + 1 : ℕ) : ℤ) * (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_ge
      have h1 : (a : ℤ) ^ (n - 1) = (a : ℤ) ^ (n - 2) * (a : ℤ) := by
        rw [← pow_succ]; congr 1; omega
      rw [h1]
      calc (s : ℤ) ^ (n - 2) * ((M + 1 : ℕ) : ℤ) * (b : ℤ)
          = (s : ℤ) ^ (n - 2) * (((M + 1 : ℕ) : ℤ) * (b : ℤ)) := by ring
        _ ≤ (a : ℤ) ^ (n - 2) * (a : ℤ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hsa _) ha_geZ (by positivity) (by positivity)
    have hRHS_pos : (0 : ℤ) ≤ ((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ) := by
      have h1 : D * s ≤ M * D + 1 := by
        calc D * s ≤ D * M := Nat.mul_le_mul_left D hs_le
          _ = M * D := mul_comm D M
          _ ≤ M * D + 1 := Nat.le_succ _
      have : (D : ℤ) * (s : ℤ) ≤ ((M * D + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      linarith
    have hcoef : (s : ℤ) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) ≤
        (k : ℤ) * ((M + 1 : ℕ) : ℤ) * ((D - 1 : ℕ) : ℤ) * (b : ℤ) := by
      have hkb1 : (1 : ℤ) ≤ (k : ℤ) * (b : ℤ) := by
        have : 1 ≤ k * b := Nat.mul_pos hk hb
        exact_mod_cast this
      rcases hMD_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs_rng with rfl | rfl | rfl <;> norm_num <;> linarith
      · have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hs_rng with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
      · have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
        rcases hs_rng with rfl | rfl | rfl | rfl | rfl
        · norm_num; linarith
        · norm_num; linarith
        · have hkb2 : 2 ≤ k * b := by
            by_cases hb1 : b = 1
            · subst hb1; simp [c] at hc1; omega
            · have : 2 ≤ b := by omega
              calc 2 = 1 * 2 := (one_mul 2).symm
                _ ≤ k * b := Nat.mul_le_mul hk this
          have hkb2Z : (2 : ℤ) ≤ (k : ℤ) * (b : ℤ) := by exact_mod_cast hkb2
          norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
    have hge_all : (r : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) ≤
        (k : ℤ) * (a : ℤ) ^ (n - 1) * ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) := by
      have hspow : (s : ℤ) ^ (n - 1) = (s : ℤ) ^ (n - 2) * (s : ℤ) := by
        rw [← pow_succ]; congr 1; omega
      have hrZ : (r : ℤ) ≤ (b : ℤ) := by exact_mod_cast hr
      calc (r : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ))
          ≤ (b : ℤ) * (s : ℤ) ^ (n - 1) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrZ (by positivity)) hRHS_pos
        _ = (b : ℤ) * (s : ℤ) ^ (n - 2) *
              ((s : ℤ) * (((M * D + 1 : ℕ) : ℤ) - (D : ℤ) * (s : ℤ))) := by rw [hspow]; ring
        _ ≤ (b : ℤ) * (s : ℤ) ^ (n - 2) *
              ((k : ℤ) * ((M + 1 : ℕ) : ℤ) * ((D - 1 : ℕ) : ℤ) * (b : ℤ)) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (k : ℤ) * ((s : ℤ) ^ (n - 2) * ((M + 1 : ℕ) : ℤ) * (b : ℤ)) *
              (((D - 1 : ℕ) : ℤ) * (b : ℤ)) := by ring
        _ ≤ (k : ℤ) * (a : ℤ) ^ (n - 1) *
              ((D : ℤ) * (a : ℤ) - ((M * D + 1 : ℕ) : ℤ) * (b : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by positivity)) hDa_ge
              (by positivity) (by positivity)
    linarith

/-- Part 1 in `ℕ`: for `(M, D) ∈ {(2, 2), (3, 4), (4, 4)}`, `D * numP < (M * D + 1) * numQ`
implies `numP ≤ M ^ n * den`. -/
theorem part1_nat {M D n k b r s : ℕ}
    (hMD_case : (M = 2 ∧ D = 2) ∨ (M = 3 ∧ D = 4) ∨ (M = 4 ∧ D = 4))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 1 ≤ b) (hr : r ≤ b)
    (hlt : D * bpz17NumP n k b r s < (M * D + 1) * bpz17NumQ n k b r s) :
    bpz17NumP n k b r s ≤ M ^ n * bpz17Den n k b r := by
  have hDpos : 1 ≤ D := by rcases hMD_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  by_cases hn1 : n = 1
  · subst hn1
    rw [numP_n1] at hlt ⊢
    rw [numQ_n1] at hlt
    have hden : 0 < bpz17Den 1 k b r := den_pos hk hb
    have h1 : D * (k + s) < M * D + 1 := by
      have : D * (k + s) * bpz17Den 1 k b r < (M * D + 1) * bpz17Den 1 k b r := by
        linarith [show D * ((k + s) * bpz17Den 1 k b r) = D * (k + s) * bpz17Den 1 k b r by ring]
      exact Nat.lt_of_mul_lt_mul_right this
    have hks : k + s ≤ M := by
      have : D * (k + s) ≤ D * M := by
        have : M * D = D * M := mul_comm M D
        omega
      exact Nat.le_of_mul_le_mul_left this hDpos
    rw [pow_one]
    exact Nat.mul_le_mul_right _ hks
  · have hn2 : 2 ≤ n := by omega
    by_cases ha : bpz17A n k b r s ≤ M * b
    · have hs : s ≤ M := by
        have hsb : s * b ≤ M * b := by unfold bpz17A at ha; omega
        exact Nat.le_of_mul_le_mul_right hsb hb
      exact numP_le_pow_mul_den_of_a_le ha hs
    · exact (part1_impossible_of_a_gt hMD_case hn2 hk hb hr (by omega) hlt).elim

end BPZGapsProof

end GoodBox
