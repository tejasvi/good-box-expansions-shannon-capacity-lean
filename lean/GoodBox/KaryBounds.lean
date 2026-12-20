import GoodBox.Spec

/-!
# Quantitative two-sided bounds on `log F_k(m)` (Theorem 4.6, parts (2) and (3))

This file proves the monotonicity, telescoping sum identity, upper bound (Theorem 4.6(2)), and
lower bound (Theorem 4.6(3)) for the `k`-ary recurrence `karyF k m`.
-/

namespace GoodBox
namespace KaryProof

/-! ### 1. Basic properties of `karyF` -/

lemma karyF_zero (k : ℕ) : karyF k 0 = 1 := by
  unfold karyF; simp

lemma karyF_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    karyF k (m + 1) = karyF k m + karyF k ((m + k - 1) / k) := by
  conv_lhs => unfold karyF
  have h : 1 ≤ m + 1 ∧ 2 ≤ k := ⟨Nat.succ_pos m, hk⟩
  simp [h]

lemma karyF_one {k : ℕ} (hk : 2 ≤ k) : karyF k 1 = 2 := by
  rw [karyF_succ hk 0, karyF_zero, show (0 + k - 1) / k = 0 from Nat.div_eq_of_lt (by omega),
    karyF_zero]

lemma karyF_pos (k m : ℕ) : 1 ≤ karyF k m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 1 ≤ m ∧ 2 ≤ k
    · rcases m with _ | m
      · exact absurd h.1 (by omega)
      · rw [karyF_succ h.2 m]
        have := ih m (Nat.lt_succ_self m)
        omega
    · unfold karyF; simp [h]

lemma karyF_mono {k : ℕ} (hk : 2 ≤ k) : Monotone (karyF k) :=
  monotone_nat_of_le_succ fun m => by
    rw [karyF_succ hk m]
    exact Nat.le_add_right _ _

lemma karyF_eq_one_add_sum {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    karyF k m = 1 + ∑ j ∈ Finset.range m, karyF k ((j + k - 1) / k) := by
  induction m with
  | zero => simp [karyF_zero]
  | succ m ih =>
    rw [karyF_succ hk m, ih, Finset.sum_range_succ]
    ring

lemma karyF_le_mul_ceil {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    karyF k m ≤ (m + 1) * karyF k ((m + k - 1) / k) := by
  rw [karyF_eq_one_add_sum hk m]
  have hsum : ∑ j ∈ Finset.range m, karyF k ((j + k - 1) / k) ≤
      m * karyF k ((m + k - 1) / k) := by
    calc ∑ j ∈ Finset.range m, karyF k ((j + k - 1) / k)
        ≤ ∑ _j ∈ Finset.range m, karyF k ((m + k - 1) / k) := by
          refine Finset.sum_le_sum fun j hj => karyF_mono hk ?_
          have hjm : j < m := Finset.mem_range.mp hj
          exact Nat.div_le_div_right (by omega)
      _ = m * karyF k ((m + k - 1) / k) := by simp
  have h1 : 1 ≤ karyF k ((m + k - 1) / k) := karyF_pos k _
  calc 1 + ∑ j ∈ Finset.range m, karyF k ((j + k - 1) / k)
      ≤ karyF k ((m + k - 1) / k) + m * karyF k ((m + k - 1) / k) := Nat.add_le_add h1 hsum
    _ = (m + 1) * karyF k ((m + k - 1) / k) := by ring

lemma sum_range_cast_real (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-! ### 2. Part (2): Upper bound on `log F_k(m)` -/

theorem karyF_log_upper {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    Real.log (karyF k m : ℝ) ≤
      (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) +
      (1 / 2 + Real.log 3 / Real.log (k : ℝ)) * Real.log (m : ℝ) +
      Real.log 6 + Real.log (k : ℝ) / 8 := by
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hkR
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hmR
  let x : ℝ := Real.log (m : ℝ) / Real.log (k : ℝ)
  have hx_pos : 0 < x := div_pos hlogm_pos hlogk_pos
  let L : ℕ := Nat.ceil x
  have hL_ge : x ≤ (L : ℝ) := Nat.le_ceil x
  have hL_lt : (L : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hL_pos : 1 ≤ L := by
    by_contra h
    have h0 : L = 0 := by omega
    rw [h0, Nat.cast_zero] at hL_ge
    linarith
  let mSeq : ℕ → ℕ := fun j => (m - 1) / k ^ j + 1
  have hmSeq0 : mSeq 0 = m := by simp [mSeq]; omega
  have hmSeq_step : ∀ j, (mSeq j + k - 1) / k = mSeq (j + 1) := fun j => by
    simp only [mSeq]
    have h1 : (m - 1) / k ^ j + 1 + k - 1 = (m - 1) / k ^ j + k := by
      rw [Nat.add_assoc, Nat.add_sub_assoc (by omega), Nat.add_sub_cancel_left]
    rw [h1, Nat.add_div_right _ (by omega : 0 < k), Nat.div_div_eq_div_mul, ← pow_succ]
  have hm_le_kL : m ≤ k ^ L := by
    have hlog_le : Real.log (m : ℝ) ≤ Real.log ((k : ℝ) ^ L) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlogk_pos).mp hL_ge
    have hR : (m : ℝ) ≤ (k : ℝ) ^ L :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    exact_mod_cast hR
  have hmSeqL : mSeq L = 1 := by
    simp only [mSeq, Nat.div_eq_of_lt (by omega : m - 1 < k ^ L)]
  have hstep_log : ∀ j < L,
      Real.log (karyF k (mSeq j) : ℝ) ≤
        Real.log 3 + Real.log (m : ℝ) - (j : ℝ) * Real.log (k : ℝ) +
        Real.log (karyF k (mSeq (j + 1)) : ℝ) := by
    intro j hjL
    have hjx : (j : ℝ) < x := by
      have : j < Nat.ceil x := hjL
      exact (Nat.lt_ceil).mp this
    have hkj_lt_m : (k : ℝ) ^ j < (m : ℝ) := by
      have h1 : Real.log ((k : ℝ) ^ j) < Real.log (m : ℝ) := by
        rw [Real.log_pow]
        exact (lt_div_iff₀ hlogk_pos).mp hjx
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
    have hkj_pos : (0 : ℝ) < (k : ℝ) ^ j := by positivity
    have hq_le : (((m - 1) / k ^ j : ℕ) : ℝ) ≤ (m : ℝ) / (k : ℝ) ^ j := by
      rw [le_div_iff₀ hkj_pos]
      have h1 : (m - 1) / k ^ j * k ^ j ≤ m - 1 := Nat.div_mul_le_self (m - 1) (k ^ j)
      have h2 : (m - 1) / k ^ j * k ^ j ≤ m := h1.trans (Nat.sub_le m 1)
      exact_mod_cast h2
    have hm1_le : ((mSeq j + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) / (k : ℝ) ^ j := by
      have hdiv_gt : (1 : ℝ) < (m : ℝ) / (k : ℝ) ^ j := (one_lt_div hkj_pos).mpr hkj_lt_m
      have hcast : ((mSeq j + 1 : ℕ) : ℝ) = (((m - 1) / k ^ j : ℕ) : ℝ) + 2 := by
        simp only [mSeq]; push_cast; ring
      rw [hcast]
      have : 3 * (m : ℝ) / (k : ℝ) ^ j = (m : ℝ) / (k : ℝ) ^ j + 2 * ((m : ℝ) / (k : ℝ) ^ j) := by
        ring
      linarith
    have hF_le : (karyF k (mSeq j) : ℝ) ≤
        (3 * (m : ℝ) / (k : ℝ) ^ j) * (karyF k (mSeq (j + 1)) : ℝ) := by
      have hnat : karyF k (mSeq j) ≤ (mSeq j + 1) * karyF k (mSeq (j + 1)) := by
        rw [← hmSeq_step j]
        exact karyF_le_mul_ceil hk (by simp [mSeq])
      have hR : (karyF k (mSeq j) : ℝ) ≤ ((mSeq j + 1 : ℕ) : ℝ) * (karyF k (mSeq (j + 1)) : ℝ) := by
        exact_mod_cast hnat
      exact hR.trans (mul_le_mul_of_nonneg_right hm1_le (Nat.cast_nonneg _))
    have hFpos1 : (0 : ℝ) < (karyF k (mSeq j) : ℝ) := Nat.cast_pos.mpr (karyF_pos k _)
    have hFpos2 : (0 : ℝ) < (karyF k (mSeq (j + 1)) : ℝ) := Nat.cast_pos.mpr (karyF_pos k _)
    have h3m_pos : (0 : ℝ) < 3 * (m : ℝ) / (k : ℝ) ^ j := by positivity
    calc Real.log (karyF k (mSeq j) : ℝ)
        ≤ Real.log ((3 * (m : ℝ) / (k : ℝ) ^ j) * (karyF k (mSeq (j + 1)) : ℝ)) :=
          Real.log_le_log hFpos1 hF_le
      _ = Real.log (3 * (m : ℝ) / (k : ℝ) ^ j) + Real.log (karyF k (mSeq (j + 1)) : ℝ) :=
          Real.log_mul h3m_pos.ne' hFpos2.ne'
      _ = Real.log 3 + Real.log (m : ℝ) - (j : ℝ) * Real.log (k : ℝ) +
            Real.log (karyF k (mSeq (j + 1)) : ℝ) := by
          rw [Real.log_div (by positivity) hkj_pos.ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow]
  have htelesc : ∀ r ≤ L, Real.log (karyF k m : ℝ) ≤
      (∑ j ∈ Finset.range r, (Real.log 3 + Real.log (m : ℝ) - (j : ℝ) * Real.log (k : ℝ))) +
      Real.log (karyF k (mSeq r) : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp [hmSeq0]
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := hstep_log r hr
      rw [Finset.sum_range_succ]
      linarith
  have hmain := htelesc L le_rfl
  rw [hmSeqL, karyF_one hk, Nat.cast_ofNat] at hmain
  have hsum_eval : ∑ j ∈ Finset.range L, (Real.log 3 + Real.log (m : ℝ) - (j : ℝ) * Real.log (k : ℝ)) =
      (L : ℝ) * Real.log 3 + (L : ℝ) * Real.log (m : ℝ) -
      ((L : ℝ) * ((L : ℝ) - 1) / 2) * Real.log (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, sum_range_cast_real]
  rw [hsum_eval] at hmain
  set θ : ℝ := (L : ℝ) - x
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hL_ge
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr hL_lt
  have hL_eq : (L : ℝ) = x + θ := by simp only [θ]; ring
  have hlogm_eq : Real.log (m : ℝ) = x * Real.log (k : ℝ) := by
    simp only [x]; field_simp [hlogk_pos.ne']
  have hquad : (L : ℝ) * Real.log (m : ℝ) - ((L : ℝ) * ((L : ℝ) - 1) / 2) * Real.log (k : ℝ) ≤
      (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) + (1 / 2) * Real.log (m : ℝ) +
      Real.log (k : ℝ) / 8 := by
    have hθ_sq : θ * (1 - θ) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    have hid : (L : ℝ) * Real.log (m : ℝ) - ((L : ℝ) * ((L : ℝ) - 1) / 2) * Real.log (k : ℝ) =
        Real.log (k : ℝ) * (x ^ 2 / 2 + x / 2 + θ * (1 - θ) / 2) := by
      rw [hL_eq, hlogm_eq]; ring
    have hrhs : (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) + (1 / 2) * Real.log (m : ℝ) +
        Real.log (k : ℝ) / 8 = Real.log (k : ℝ) * (x ^ 2 / 2 + x / 2 + 1 / 8) := by
      rw [hlogm_eq]; field_simp [hlogk_pos.ne']
    rw [hid, hrhs]
    exact mul_le_mul_of_nonneg_left (by linarith) hlogk_pos.le
  have hlog3 : (L : ℝ) * Real.log 3 + Real.log 2 ≤
      (Real.log 3 / Real.log (k : ℝ)) * Real.log (m : ℝ) + Real.log 6 := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog6 : Real.log 3 + Real.log 2 = Real.log 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hx3 : x * Real.log 3 = (Real.log 3 / Real.log (k : ℝ)) * Real.log (m : ℝ) := by
      simp only [x]; ring
    rw [hL_eq, add_mul, hx3]
    nlinarith
  linarith

/-! ### 3. Part (3): Lower bound on `log F_k(m)` -/

private lemma bernoulli_sub {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ s : ℕ, 1 - (s : ℝ) * α ≤ (1 - α) ^ s
  | 0 => by simp
  | s + 1 => by
    have ih := bernoulli_sub h0 h1 s
    have h1a : 0 ≤ 1 - α := by linarith
    have hmul : (1 - (s : ℝ) * α) * (1 - α) ≤ (1 - α) ^ s * (1 - α) :=
      mul_le_mul_of_nonneg_right ih h1a
    rw [← pow_succ] at hmul
    have hexp : 1 - ((s + 1 : ℕ) : ℝ) * α ≤ (1 - (s : ℝ) * α) * (1 - α) := by
      push_cast
      have : 0 ≤ (s : ℝ) * α ^ 2 := by positivity
      nlinarith
    exact hexp.trans hmul

private noncomputable def karyLowSeq (k m : ℕ) (α : ℝ) : ℕ → ℕ
  | 0 => m
  | s + 1 => Nat.ceil ((1 - α) * (karyLowSeq k m α s : ℝ) / (k : ℝ))

theorem karyF_log_lower {k m : ℕ} (hk : 2 ≤ k) (hmk2 : k ^ 2 ≤ m)
    (hm_big : 8 * (k : ℝ) * (Real.log (m : ℝ) / Real.log (k : ℝ)) ≤ (m : ℝ)) :
    (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) -
      Real.log (m : ℝ) * Real.log (8 * (Real.log (m : ℝ) / Real.log (k : ℝ))) / Real.log (k : ℝ) -
      Real.log (k : ℝ) ≤ Real.log (karyF k m : ℝ) := by
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_ge4 : 4 ≤ m := by
    have : 2 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hkR
  let x : ℝ := Real.log (m : ℝ) / Real.log (k : ℝ)
  have hx_ge2 : 2 ≤ x := by
    have hk2R : (k : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmk2
    have hlog2 : 2 * Real.log (k : ℝ) ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log (by positivity) hk2R
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    exact (le_div_iff₀ hlogk_pos).mpr hlog2
  have hx_pos : 0 < x := by linarith
  have h8x_pos : 0 < 8 * x := by positivity
  have hratio_ge_k : (k : ℝ) ≤ (m : ℝ) / (8 * x) := (le_div_iff₀ h8x_pos).mpr (by linarith)
  have hratio_pos : 0 < (m : ℝ) / (8 * x) := div_pos hm_pos h8x_pos
  let u : ℝ := Real.log ((m : ℝ) / (8 * x)) / Real.log (k : ℝ)
  have hu_ge1 : 1 ≤ u := by
    have h1 : Real.log (k : ℝ) ≤ Real.log ((m : ℝ) / (8 * x)) :=
      Real.log_le_log hk_pos hratio_ge_k
    exact (le_div_iff₀ hlogk_pos).mpr (by simpa using h1)
  have hu_eq : u = x - Real.log (8 * x) / Real.log (k : ℝ) := by
    simp only [u, x, Real.log_div hm_pos.ne' h8x_pos.ne', sub_div]
  have hu_lt_x : u < x := by
    have h8x_gt1 : 1 < 8 * x := by linarith
    have hlog8x_pos : 0 < Real.log (8 * x) := Real.log_pos h8x_gt1
    have hdiv_pos : 0 < Real.log (8 * x) / Real.log (k : ℝ) := div_pos hlog8x_pos hlogk_pos
    linarith
  let α : ℝ := 1 / (2 * x)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    simp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1α_pos : 0 < 1 - α := by linarith
  let S : ℕ := Nat.floor u
  have hS_le : (S : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_lt_S1 : u < (S : ℝ) + 1 := Nat.lt_floor_add_one u
  have hS_ge1 : 1 ≤ S := by
    have : 1 ≤ Nat.floor u := Nat.le_floor (by simpa using hu_ge1)
    exact this
  let mLow : ℕ → ℕ := karyLowSeq k m α
  have hmLow0 : mLow 0 = m := rfl
  have hmLow_succ : ∀ s, mLow (s + 1) = Nat.ceil ((1 - α) * (mLow s : ℝ) / (k : ℝ)) := fun _ => rfl
  have hmLow_ge : ∀ s : ℕ, ((1 - α) / (k : ℝ)) ^ s * (m : ℝ) ≤ (mLow s : ℝ) := by
    intro s
    induction s with
    | zero => simp [hmLow0]
    | succ s ih =>
      rw [hmLow_succ s, pow_succ', mul_assoc]
      calc ((1 - α) / (k : ℝ)) * (((1 - α) / (k : ℝ)) ^ s * (m : ℝ))
          ≤ ((1 - α) / (k : ℝ)) * (mLow s : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 - α) * (mLow s : ℝ) / (k : ℝ) := by ring
        _ ≤ (Nat.ceil ((1 - α) * (mLow s : ℝ) / (k : ℝ)) : ℝ) := Nat.le_ceil _
  have hstep_log : ∀ s < S,
      (u - (s : ℝ)) * Real.log (k : ℝ) + Real.log (karyF k (mLow (s + 1)) : ℝ) ≤
        Real.log (karyF k (mLow s) : ℝ) := by
    intro s hsS
    have hs_lt_u : (s : ℝ) < u := lt_of_lt_of_le (Nat.cast_lt.mpr hsS) hS_le
    have hs_lt_x : (s : ℝ) < x := hs_lt_u.trans hu_lt_x
    have hbern : 1 / 2 ≤ (1 - α) ^ s := by
      have h1 := bernoulli_sub hα_pos.le (by linarith : α ≤ 1) s
      have h2 : (s : ℝ) * α ≤ 1 / 2 := by
        simp only [α]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := by positivity
    have hms_ge : (m : ℝ) / (2 * (k : ℝ) ^ s) ≤ (mLow s : ℝ) := by
      have h1 := hmLow_ge s
      rw [div_pow] at h1
      calc (m : ℝ) / (2 * (k : ℝ) ^ s) = (1 / 2) / (k : ℝ) ^ s * (m : ℝ) := by ring
        _ ≤ (1 - α) ^ s / (k : ℝ) ^ s * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbern hks_pos.le) hm_pos.le
        _ ≤ (mLow s : ℝ) := h1
    have hks_le : (k : ℝ) ^ s ≤ (m : ℝ) / (8 * x * (k : ℝ)) := by
      have hs1 : (s : ℝ) + 1 ≤ u := by
        have hnat : ((s + 1 : ℕ) : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hsS
        rw [Nat.cast_add, Nat.cast_one] at hnat
        exact hnat.trans hS_le
      have hlog : Real.log ((k : ℝ) ^ (s + 1)) ≤ Real.log ((m : ℝ) / (8 * x)) := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact (le_div_iff₀ hlogk_pos).mp hs1
      have hpow : (k : ℝ) ^ (s + 1) ≤ (m : ℝ) / (8 * x) :=
        (Real.log_le_log_iff (by positivity) hratio_pos).mp hlog
      rw [pow_succ] at hpow
      calc (k : ℝ) ^ s = (k : ℝ) ^ s * (k : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ ((m : ℝ) / (8 * x)) / (k : ℝ) := div_le_div_of_nonneg_right hpow hk_pos.le
        _ = (m : ℝ) / (8 * x * (k : ℝ)) := by rw [div_div]
    have hαms_ge : 4 ≤ α * (mLow s : ℝ) := by
      have h1 : (m : ℝ) / (4 * x * (k : ℝ) ^ s) ≤ α * (mLow s : ℝ) := by
        calc (m : ℝ) / (4 * x * (k : ℝ) ^ s) = α * ((m : ℝ) / (2 * (k : ℝ) ^ s)) := by
              simp only [α]; field_simp [hx_pos.ne', hks_pos.ne']; ring
          _ ≤ α * (mLow s : ℝ) := mul_le_mul_of_nonneg_left hms_ge hα_pos.le
      have h2 : 2 * (k : ℝ) ≤ (m : ℝ) / (4 * x * (k : ℝ) ^ s) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : 4 * x * (k : ℝ) ^ s ≤ (m : ℝ) / (2 * (k : ℝ)) := by
          calc 4 * x * (k : ℝ) ^ s ≤ 4 * x * ((m : ℝ) / (8 * x * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hks_le (by positivity)
            _ = (m : ℝ) / (2 * (k : ℝ)) := by field_simp [hx_pos.ne', hk_pos.ne']; ring
        calc 2 * (k : ℝ) * (4 * x * (k : ℝ) ^ s)
            ≤ 2 * (k : ℝ) * ((m : ℝ) / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (m : ℝ) := by field_simp [hk_pos.ne']
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    let A : ℕ := Nat.ceil ((1 - α) * (mLow s : ℝ))
    have hA_lt : (A : ℝ) < (1 - α) * (mLow s : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg h1α_pos.le (Nat.cast_nonneg _))
    have hA_le : A ≤ mLow s := by
      have hR : (A : ℝ) ≤ (mLow s : ℝ) := by linarith
      exact_mod_cast hR
    have hcount_ge : (m : ℝ) / (8 * x * (k : ℝ) ^ s) ≤ ((mLow s - A : ℕ) : ℝ) := by
      rw [Nat.cast_sub hA_le]
      have h1 : α * (mLow s : ℝ) / 2 ≤ (mLow s : ℝ) - (A : ℝ) := by linarith
      have h2 : (m : ℝ) / (8 * x * (k : ℝ) ^ s) ≤ α * (mLow s : ℝ) / 2 := by
        calc (m : ℝ) / (8 * x * (k : ℝ) ^ s) = α * ((m : ℝ) / (2 * (k : ℝ) ^ s)) / 2 := by
              simp only [α]; field_simp [hx_pos.ne', hks_pos.ne']; ring
          _ ≤ α * (mLow s : ℝ) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hms_ge hα_pos.le) (by norm_num)
      exact h2.trans h1
    have hF_step : ((mLow s - A : ℕ) : ℝ) * (karyF k (mLow (s + 1)) : ℝ) ≤
        (karyF k (mLow s) : ℝ) := by
      have hnat : (mLow s - A) * karyF k (mLow (s + 1)) ≤ karyF k (mLow s) := by
        rw [karyF_eq_one_add_sum hk (mLow s)]
        have hsub : Finset.Ico A (mLow s) ⊆ Finset.range (mLow s) := fun j hj =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        have hsum1 : ∑ j ∈ Finset.Ico A (mLow s), karyF k (mLow (s + 1)) ≤
            ∑ j ∈ Finset.Ico A (mLow s), karyF k ((j + k - 1) / k) := by
          refine Finset.sum_le_sum fun j hj => karyF_mono hk ?_
          rw [hmLow_succ s]
          refine Nat.ceil_le.mpr ?_
          have hAj : (A : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
          have h1 : (1 - α) * (mLow s : ℝ) ≤ (j : ℝ) := (Nat.le_ceil _).trans hAj
          have h2 : (j : ℝ) ≤ (k : ℝ) * (((j + k - 1) / k : ℕ) : ℝ) := by
            have hjle : j ≤ k * ((j + k - 1) / k) := by
              by_cases hj0 : j = 0
              · subst hj0; exact Nat.zero_le _
              · have hlt : j + k - 1 < k * ((j + k - 1) / k) + k := by
                  have := Nat.lt_div_mul_add (a := j + k - 1) (b := k) (by omega)
                  rw [mul_comm] at this; exact this
                omega
            exact_mod_cast hjle
          exact (div_le_iff₀ hk_pos).mpr (h1.trans (by linarith))
        have hsum2 : ∑ j ∈ Finset.Ico A (mLow s), karyF k ((j + k - 1) / k) ≤
            ∑ j ∈ Finset.range (mLow s), karyF k ((j + k - 1) / k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        have hcard : ∑ _j ∈ Finset.Ico A (mLow s), karyF k (mLow (s + 1)) =
            (mLow s - A) * karyF k (mLow (s + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        omega
      exact_mod_cast hnat
    have hcoeff_pos : 0 < (m : ℝ) / (8 * x * (k : ℝ) ^ s) := by positivity
    have hF1_pos : (0 : ℝ) < (karyF k (mLow (s + 1)) : ℝ) := Nat.cast_pos.mpr (karyF_pos k _)
    have hmul_le : ((m : ℝ) / (8 * x * (k : ℝ) ^ s)) * (karyF k (mLow (s + 1)) : ℝ) ≤
        (karyF k (mLow s) : ℝ) :=
      (mul_le_mul_of_nonneg_right hcount_ge hF1_pos.le).trans hF_step
    have hlog_coeff : Real.log ((m : ℝ) / (8 * x * (k : ℝ) ^ s)) =
        (u - (s : ℝ)) * Real.log (k : ℝ) := by
      have heq : (m : ℝ) / (8 * x * (k : ℝ) ^ s) = ((m : ℝ) / (8 * x)) / (k : ℝ) ^ s := by
        rw [div_div]
      rw [heq, Real.log_div hratio_pos.ne' hks_pos.ne', Real.log_pow]
      simp only [u]
      field_simp [hlogk_pos.ne']
    calc (u - (s : ℝ)) * Real.log (k : ℝ) + Real.log (karyF k (mLow (s + 1)) : ℝ)
        = Real.log ((m : ℝ) / (8 * x * (k : ℝ) ^ s)) + Real.log (karyF k (mLow (s + 1)) : ℝ) := by
          rw [hlog_coeff]
      _ = Real.log (((m : ℝ) / (8 * x * (k : ℝ) ^ s)) * (karyF k (mLow (s + 1)) : ℝ)) :=
          (Real.log_mul hcoeff_pos.ne' hF1_pos.ne').symm
      _ ≤ Real.log (karyF k (mLow s) : ℝ) := Real.log_le_log (mul_pos hcoeff_pos hF1_pos) hmul_le
  have htelesc : ∀ r ≤ S,
      (∑ s ∈ Finset.range r, (u - (s : ℝ)) * Real.log (k : ℝ)) +
        Real.log (karyF k (mLow r) : ℝ) ≤ Real.log (karyF k m : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp [hmLow0]
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := hstep_log r hr
      rw [Finset.sum_range_succ]
      linarith
  have hmain := htelesc S le_rfl
  have hlog_end : 0 ≤ Real.log (karyF k (mLow S) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast karyF_pos k (mLow S))
  have hsum_eval : ∑ s ∈ Finset.range S, (u - (s : ℝ)) * Real.log (k : ℝ) =
      ((S : ℝ) * u - (S : ℝ) * ((S : ℝ) - 1) / 2) * Real.log (k : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_cast_real]
  rw [hsum_eval] at hmain
  have hquad : u ^ 2 / 2 - 1 ≤ (S : ℝ) * u - (S : ℝ) * ((S : ℝ) - 1) / 2 := by
    have hdiff_lt : u - (S : ℝ) < 1 := by linarith
    have hdiff_nn : 0 ≤ u - (S : ℝ) := by linarith
    have hsq : (u - (S : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    nlinarith
  have hu_sq : (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) -
      Real.log (m : ℝ) * Real.log (8 * x) / Real.log (k : ℝ) - Real.log (k : ℝ) ≤
      (u ^ 2 / 2 - 1) * Real.log (k : ℝ) := by
    have hlogm_eq : Real.log (m : ℝ) = x * Real.log (k : ℝ) := by
      simp only [x]; field_simp [hlogk_pos.ne']
    have hsq0 : 0 ≤ (Real.log (8 * x) / Real.log (k : ℝ)) ^ 2 / 2 := by positivity
    have h1 : x ^ 2 / 2 - x * (Real.log (8 * x) / Real.log (k : ℝ)) - 1 ≤ u ^ 2 / 2 - 1 := by
      rw [hu_eq]; nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlogk_pos.le
    have hlhs : (x ^ 2 / 2 - x * (Real.log (8 * x) / Real.log (k : ℝ)) - 1) * Real.log (k : ℝ) =
        (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) -
        Real.log (m : ℝ) * Real.log (8 * x) / Real.log (k : ℝ) - Real.log (k : ℝ) := by
      rw [hlogm_eq]; field_simp [hlogk_pos.ne']
    linarith
  have hmul_quad := mul_le_mul_of_nonneg_right hquad hlogk_pos.le
  linarith

end KaryProof
end GoodBox
