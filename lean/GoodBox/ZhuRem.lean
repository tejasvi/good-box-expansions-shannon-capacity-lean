import GoodBox.Spec3
import GoodBox.ZhuMain

/-!
# Section 2 (Remark 2.6): lower bound on `g_n`, `r_n < 2 d_n`, and shift-ansatz slope tightness

Proves `GoodBox.rem_zhu_limits : GoodBox.stmt_rem_zhu_limits`:
1. `zhuF (n + 1) (a + 1) ≤ gRec n a` for all `n ≥ 1, a ≥ 1`;
2. `zhuR n < 2 * redD n` for all `n ≥ 2`;
3. `(t - 1) * c ≤ 2 * t * m + t * (t - 2)` under the shift-ansatz constraints of Proposition 2.3.
-/

namespace GoodBox

namespace ZhuCertProof

open ZhuProof

/-! ### Part 1: `zhuF (n + 1) (a + 1) ≤ gRec n a` -/

lemma zhuF_le_step (n x : ℕ) (hx : 1 ≤ x) :
    zhuF n x ≤ zhuF n (x + 1) + zhuF n (2 * x) := by
  by_cases hlt : x < n
  · rw [zhuF_of_lt hx hlt]
  · rw [zhuF_of_ge (by omega : n ≤ x), zhuF_of_ge (by omega : n ≤ x + 1),
      zhuF_of_ge (by omega : n ≤ 2 * x)]
    omega

lemma zhuF_le_chain (n x : ℕ) (hx : 1 ≤ x) :
    ∀ k : ℕ, zhuF n x ≤ zhuF n (x + k) + ∑ j ∈ Finset.range k, zhuF n (2 * (x + j)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := zhuF_le_step n (x + k) (by omega)
    have hadd : x + (k + 1) = x + k + 1 := by omega
    rw [hadd]
    omega

lemma zhuF_succ_le_gRec {n : ℕ} (_hn : 1 ≤ n) :
    ∀ a : ℕ, 1 ≤ a → zhuF (n + 1) (a + 1) ≤ gRec n a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ a → zhuF (n + 1) (a + 1) ≤ gRec n a from
    fun a ha => h (n - a) a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk ha
    by_cases hlt : a < n
    · rcases gRec_achieves ha hlt with h2 | ⟨t, ht2, hgt⟩
      · rw [h2, zhuF_of_lt (by omega : 1 ≤ a + 1) (by omega : a + 1 < n + 1)]
        have i1 := ih (n - (a + 1)) (by omega) (a + 1) rfl (by omega)
        have i2 := ih (n - 2 * a) (by omega) (2 * a) rfl (by omega)
        have hanti : zhuF (n + 1) (2 * (a + 1)) ≤ zhuF (n + 1) (2 * a + 1) :=
          zhuF_antitone (by omega) (by omega)
        omega
      · rw [hgt]
        have hchain := zhuF_le_chain (n + 1) (a + 1) (by omega) t
        have i_top := ih (n - (a + t)) (by omega) (a + t) rfl (by omega)
        have hsum : ∑ j ∈ Finset.range t, zhuF (n + 1) (2 * (a + 1 + j)) ≤
            ∑ j ∈ Finset.range t, gRec n (2 * a + 2 * j + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := ih (n - (2 * a + 2 * j + 1)) (by omega) (2 * a + 2 * j + 1) rfl (by omega)
          have heq : 2 * (a + 1 + j) = 2 * a + 2 * j + 1 + 1 := by omega
          rwa [heq]
        have heq_top : a + 1 + t = a + t + 1 := by omega
        rw [heq_top] at hchain
        omega
    · rw [zhuF_of_ge (by omega : n + 1 ≤ a + 1), gRec_of_ge (by omega : n ≤ a)]

/-! ### Part 2: `zhuR n < 2 * redD n` for all `n ≥ 2` -/

lemma zhuF_le_succ_n (n : ℕ) : ∀ a : ℕ, 1 ≤ a → zhuF n a ≤ zhuF (n + 1) a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ a → zhuF n a ≤ zhuF (n + 1) a from
    fun a ha => h (n - a) a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk ha
    by_cases hlt : a < n
    · rw [zhuF_of_lt ha hlt, zhuF_of_lt ha (by omega : a < n + 1)]
      have i1 := ih (n - (a + 1)) (by omega) (a + 1) rfl (by omega)
      have i2 := ih (n - 2 * a) (by omega) (2 * a) rfl (by omega)
      omega
    · rw [zhuF_of_ge (by omega : n ≤ a)]
      exact zhuF_pos (n + 1) a

lemma zhuF_lt_succ_n {n : ℕ} :
    ∀ a : ℕ, 1 ≤ a → a ≤ n → zhuF n a < zhuF (n + 1) a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ a → a ≤ n → zhuF n a < zhuF (n + 1) a from
    fun a ha hle => h (n - a) a rfl ha hle
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk ha hle
    by_cases hlt : a < n
    · rw [zhuF_of_lt ha hlt, zhuF_of_lt ha (by omega : a < n + 1)]
      have i1 := ih (n - (a + 1)) (by omega) (a + 1) rfl (by omega) (by omega)
      have i2 := zhuF_le_succ_n n (2 * a) (by omega)
      omega
    · have haeq : a = n := by omega
      subst haeq
      rw [zhuF_of_ge le_rfl, zhuF_of_lt ha (by omega : a < a + 1),
        zhuF_of_ge le_rfl, zhuF_of_ge (by omega : a + 1 ≤ 2 * a)]
      omega

lemma zhuR_lt_two_redD {n : ℕ} (hn : 2 ≤ n) : zhuR n < 2 * redD n := by
  have h1 : zhuF (n + 1) 2 ≤ redD n := zhuF_succ_le_gRec (by omega) 1 le_rfl
  have h2 : zhuR (n + 1) = 2 * zhuF (n + 1) 2 := by
    unfold zhuR
    rw [zhuF_of_lt le_rfl (by omega : 1 < n + 1)]
    simp only [Nat.reduceAdd, Nat.reduceMul]
    omega
  have h3 : zhuR n < zhuR (n + 1) := zhuF_lt_succ_n 1 le_rfl (by omega)
  omega

/-! ### Part 3: Shift-ansatz slope tightness -/

lemma shift_diag {t m : ℕ} {w : ℕ → ℕ → ℕ}
    (h1 : ∀ s B, 1 ≤ s → s < 2 * m → B < t → w (s + 1) (B + 1) ≤ w s B + 1) :
    ∀ j : ℕ, j ≤ t → ∀ s : ℕ, 1 ≤ s → s + j ≤ 2 * m → w (s + j) j ≤ w s 0 + j := by
  intro j
  induction j with
  | zero => intro _ s _ _; simp
  | succ j ih =>
    intro hjt s hs hsm
    have hstep := h1 (s + j) j (by omega) (by omega) (by omega)
    have hprev := ih (by omega) s hs (by omega)
    have heq : s + (j + 1) = s + j + 1 := by omega
    rw [heq]
    omega

lemma shift_big_steps {t m : ℕ} {w : ℕ → ℕ → ℕ} (ht : 2 ≤ t)
    (hbig : ∀ s, 1 ≤ s → s + t ≤ 2 * m → w (s + (t - 1)) 0 ≤ w s 0 + t) :
    ∀ q : ℕ, 1 + q * (t - 1) + 1 ≤ 2 * m → w (1 + q * (t - 1)) 0 ≤ w 1 0 + q * t := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hq
    have hstep := hbig (1 + q * (t - 1)) (by omega) (by
      have hmul : (q + 1) * (t - 1) = q * (t - 1) + (t - 1) := by ring
      omega)
    have hprev := ih (by
      have hmul : (q + 1) * (t - 1) = q * (t - 1) + (t - 1) := by ring
      omega)
    have heq1 : 1 + (q + 1) * (t - 1) = 1 + q * (t - 1) + (t - 1) := by ring
    have heq2 : w 1 0 + (q + 1) * t = w 1 0 + q * t + t := by ring
    rw [heq1, heq2]
    omega

lemma shift_small_steps {m : ℕ} {w : ℕ → ℕ → ℕ}
    (hsmall : ∀ s, 1 ≤ s → s < 2 * m → w (s + 1) 0 ≤ w s 0 + 2) :
    ∀ k s : ℕ, 1 ≤ s → s + k ≤ 2 * m → w (s + k) 0 ≤ w s 0 + 2 * k := by
  intro k
  induction k with
  | zero => intro s _ _; simp
  | succ k ih =>
    intro s hs hsm
    have hstep := hsmall (s + k) (by omega) (by omega)
    have hprev := ih s hs (by omega)
    have heq : s + (k + 1) = s + k + 1 := by omega
    rw [heq]
    omega

lemma shift_slope_tight (t m c : ℕ) (w : ℕ → ℕ → ℕ) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (h1 : ∀ s B, 1 ≤ s → s < 2 * m → B < t → w (s + 1) (B + 1) ≤ w s B + 1)
    (h2 : ∀ s, 1 ≤ s → s < 2 * m → w s 0 ≤ w (s + 1) t)
    (h3 : ∀ s, 1 ≤ s → s ≤ 2 * m → w s 0 ≤ w s 1 + 1)
    (h4 : w 1 1 = 1) (h5 : w (2 * m) 0 = c) :
    (t - 1) * c ≤ 2 * t * m + t * (t - 2) := by
  have hw1 : w 1 0 ≤ 2 := by
    have := h3 1 le_rfl (by omega)
    omega
  have hsmall : ∀ s, 1 ≤ s → s < 2 * m → w (s + 1) 0 ≤ w s 0 + 2 := by
    intro s hs hlt
    have ha := h3 (s + 1) (by omega) (by omega)
    have hb := h1 s 0 hs hlt (by omega)
    simp only [Nat.zero_add] at hb
    omega
  have hbig : ∀ s, 1 ≤ s → s + t ≤ 2 * m → w (s + (t - 1)) 0 ≤ w s 0 + t := by
    intro s hs hsm
    have ha := h2 (s + (t - 1)) (by omega) (by omega)
    have hb := shift_diag h1 t le_rfl s hs hsm
    have heq : s + (t - 1) + 1 = s + t := by omega
    rw [heq] at ha
    omega
  set q : ℕ := (2 * m - 2) / (t - 1)
  set r : ℕ := (2 * m - 2) % (t - 1)
  have hdiv : q * (t - 1) + r = 2 * m - 2 := by
    rw [Nat.mul_comm q (t - 1)]
    exact Nat.div_add_mod (2 * m - 2) (t - 1)
  have hr_lt : r < t - 1 := Nat.mod_lt _ (by omega)
  have hbig_res := shift_big_steps ht hbig q (by omega)
  have hsmall_res := shift_small_steps hsmall (r + 1) (1 + q * (t - 1)) (by omega) (by omega)
  have h2m : 1 + q * (t - 1) + (r + 1) = 2 * m := by omega
  rw [h2m, h5] at hsmall_res
  have hc_le : c ≤ q * t + 2 * r + 4 := by omega
  -- Lift to `ℤ` for clean polynomial algebra in `t, m, q, r`.
  have hle_z : ((t - 1 : ℕ) : ℤ) * (c : ℤ) ≤
      (2 : ℤ) * (t : ℤ) * (m : ℤ) + (t : ℤ) * ((t - 2 : ℕ) : ℤ) := by
    have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    have ht2 : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
    have hdiv_z : (q : ℤ) * ((t : ℤ) - 1) + (r : ℤ) = 2 * (m : ℤ) - 2 := by
      have h1 : (q * (t - 1) + r : ℕ) = 2 * m - 2 := hdiv
      have h2 : ((q * (t - 1) + r : ℕ) : ℤ) = ((2 * m - 2 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2
      rw [ht1] at h2
      have h2m2 : ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 := by omega
      linarith
    have hc_z : (c : ℤ) ≤ (q : ℤ) * (t : ℤ) + 2 * (r : ℤ) + 4 := by exact_mod_cast hc_le
    have hmul_z : ((t : ℤ) - 1) * (c : ℤ) ≤
        ((t : ℤ) - 1) * ((q : ℤ) * (t : ℤ) + 2 * (r : ℤ) + 4) :=
      mul_le_mul_of_nonneg_left hc_z (by omega)
    have hident : ((t : ℤ) - 1) * ((q : ℤ) * (t : ℤ) + 2 * (r : ℤ) + 4) =
        (t : ℤ) * ((q : ℤ) * ((t : ℤ) - 1) + (r : ℤ)) +
          ((t : ℤ) - 2) * (r : ℤ) + 4 * (t : ℤ) - 4 := by ring
    have hr_le : (r : ℤ) ≤ (t : ℤ) - 2 := by omega
    have hr_mul : ((t : ℤ) - 2) * (r : ℤ) ≤ ((t : ℤ) - 2) * ((t : ℤ) - 2) :=
      mul_le_mul_of_nonneg_left hr_le (by omega)
    rw [ht1, ht2]
    nlinarith
  exact_mod_cast hle_z

end ZhuCertProof

/-- **Remark 2.6** (`rem:zhu-limits`): lower bound `g_n(a) ≥ f_{n+1}(a + 1)`, strict bound
`r_n < 2 d_n` for all `n ≥ 2`, and shift-ansatz slope tightness `(t - 1) c ≤ 2tm + t(t - 2)`. -/
theorem rem_zhu_limits : stmt_rem_zhu_limits :=
  ⟨fun _n a hn ha => ZhuCertProof.zhuF_succ_le_gRec hn a ha,
   fun _n hn => ZhuCertProof.zhuR_lt_two_redD hn,
   ZhuCertProof.shift_slope_tight⟩

end GoodBox
