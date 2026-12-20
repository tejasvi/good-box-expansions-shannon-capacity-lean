import GoodBox.ZhuExp
import Mathlib.Tactic.Linarith

/-!
# Section 2 (Theorem 2.4, parts (2)–(4)): recurrences, quantitative bounds, and Abel certificate

Proves basic properties of `zhuF`, `gRec2`, and `gRec`, exact evaluations (`zhuR 7 = 20`,
`zhuR 24 = 598`, `zhuR 26 = 786`), strict improvement `redD n ≤ gRec2 n 1 < zhuR n` for `n = 7`
and all `n ≥ 9`, the `1 - 692 / 117507` asymptotic bound for `n ≥ 26`, and the general Abel
summation certificate.
-/

namespace GoodBox

namespace ZhuProof

/-! ### Basic equations and monotonicity of `zhuF`, `gRec2`, `gRec` -/

lemma zhuF_of_lt {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    zhuF n a = zhuF n (a + 1) + zhuF n (2 * a) := by
  rw [zhuF]; simp [ha, hlt]

lemma zhuF_of_ge {n a : ℕ} (hge : n ≤ a) : zhuF n a = 1 := by
  rw [zhuF]
  have hnot : ¬ (1 ≤ a ∧ a < n) := by omega
  simp [hnot]

lemma zhuF_pos (n a : ℕ) : 1 ≤ zhuF n a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ zhuF n a from h (n - a) a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk
    by_cases hcond : 1 ≤ a ∧ a < n
    · rw [zhuF_of_lt hcond.1 hcond.2]
      have h1 := ih (n - (a + 1)) (by omega) (a + 1) rfl
      omega
    · rw [zhuF]; simp [hcond]

lemma zhuF_antitone_step {n a : ℕ} (ha : 1 ≤ a) : zhuF n (a + 1) ≤ zhuF n a := by
  by_cases hlt : a < n
  · rw [zhuF_of_lt ha hlt]; omega
  · rw [zhuF_of_ge (by omega : n ≤ a + 1), zhuF_of_ge (by omega : n ≤ a)]

lemma zhuF_antitone {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : zhuF n b ≤ zhuF n a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans (zhuF_antitone_step (by omega)) ih

lemma zhuF_upper_half {n a : ℕ} (ha : 1 ≤ a) (hle : a ≤ n) (h2 : n ≤ 2 * a) :
    zhuF n a = n - a + 1 := by
  suffices h : ∀ d a, n - a = d → 1 ≤ a → a ≤ n → n ≤ 2 * a → zhuF n a = d + 1 from
    h (n - a) a rfl ha hle h2
  intro d
  induction d with
  | zero =>
    intro a hd _ hle' _
    rw [zhuF_of_ge (by omega : n ≤ a)]
  | succ d ih =>
    intro a hd ha' hle' h2'
    rw [zhuF_of_lt ha' (by omega), zhuF_of_ge h2',
      ih (a + 1) (by omega) (by omega) (by omega) (by omega)]

/-- Leaf bound `zhuF n a ≤ zhuF M a * zhuF n M` for `1 ≤ a` and `1 ≤ M ≤ n`. -/
lemma zhuF_le_mul {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) :
    ∀ a : ℕ, 1 ≤ a → zhuF n a ≤ zhuF M a * zhuF n M := by
  suffices h : ∀ k a, M - a = k → 1 ≤ a → zhuF n a ≤ zhuF M a * zhuF n M from
    fun a ha => h (M - a) a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk ha
    by_cases hlt : a < M
    · rw [zhuF_of_lt ha (by omega : a < n), zhuF_of_lt ha hlt, Nat.add_mul]
      have h1 := ih (M - (a + 1)) (by omega) (a + 1) rfl (by omega)
      have h2 := ih (M - 2 * a) (by omega) (2 * a) rfl (by omega)
      omega
    · rw [zhuF_of_ge (by omega : M ≤ a), one_mul]
      exact zhuF_antitone hM (by omega)

lemma zhuR_le_mul {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) : zhuR n ≤ zhuR M * zhuF n M :=
  zhuF_le_mul hM hMn 1 le_rfl

lemma gRec2_of_lt {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    gRec2 n a = min (gRec2 n (a + 1) + gRec2 n (2 * a))
      (gRec2 n (a + 2) + gRec2 n (2 * a + 1) + gRec2 n (2 * a + 3) + gRec2 n (4 * a - 1)) := by
  rw [gRec2]; simp [ha, hlt]

lemma gRec2_of_ge {n a : ℕ} (hge : n ≤ a) : gRec2 n a = 1 := by
  rw [gRec2]
  have hnot : ¬ (1 ≤ a ∧ a < n) := by omega
  simp [hnot]

lemma gRec2_le_step1 {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    gRec2 n a ≤ gRec2 n (a + 1) + gRec2 n (2 * a) := by
  rw [gRec2_of_lt ha hlt]; exact min_le_left _ _

lemma gRec2_le_step2 {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    gRec2 n a ≤ gRec2 n (a + 2) + gRec2 n (2 * a + 1) + gRec2 n (2 * a + 3) + gRec2 n (4 * a - 1) := by
  rw [gRec2_of_lt ha hlt]; exact min_le_right _ _

lemma gRec2_le_zhuF (n a : ℕ) : gRec2 n a ≤ zhuF n a := by
  suffices h : ∀ k a, n - a = k → gRec2 n a ≤ zhuF n a from h (n - a) a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk
    by_cases hcond : 1 ≤ a ∧ a < n
    · have h1 := ih (n - (a + 1)) (by omega) (a + 1) rfl
      have h2 := ih (n - 2 * a) (by omega) (2 * a) rfl
      rw [zhuF_of_lt hcond.1 hcond.2]
      exact le_trans (gRec2_le_step1 hcond.1 hcond.2) (Nat.add_le_add h1 h2)
    · rw [gRec2, zhuF]; simp [hcond]

lemma gRec_of_lt {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    gRec n a = min (gRec n (a + 1) + gRec n (2 * a))
      ((Finset.Icc 2 (max 2 (n - a))).attach.inf'
        ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩, Finset.mem_attach _ _⟩
        fun x => gRec n (a + x.1) + (∑ j ∈ Finset.range x.1, gRec n (2 * a + 2 * j + 1)) +
          gRec n (cTop a x.1)) := by
  rw [gRec]; simp [ha, hlt]

lemma gRec_of_ge {n a : ℕ} (hge : n ≤ a) : gRec n a = 1 := by
  rw [gRec]
  have hnot : ¬ (1 ≤ a ∧ a < n) := by omega
  simp [hnot]

lemma gRec_pos (n a : ℕ) : 1 ≤ gRec n a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ gRec n a from h (n - a) a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk
    by_cases hcond : 1 ≤ a ∧ a < n
    · rw [gRec_of_lt hcond.1 hcond.2]
      refine le_min ?_ ?_
      · have := ih (n - (a + 1)) (by omega) (a + 1) rfl; omega
      · refine Finset.le_inf' _ _ fun x _ => ?_
        have ht2 : 2 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
        have := ih (n - (a + x.1)) (by omega) (a + x.1) rfl
        omega
    · rw [gRec]; simp [hcond]

lemma two_le_redD {n : ℕ} (hn : 2 ≤ n) : 2 ≤ redD n := by
  unfold redD
  rw [gRec_of_lt le_rfl (by omega : 1 < n)]
  refine le_min ?_ ?_
  · have h1 := gRec_pos n (1 + 1)
    have h2 := gRec_pos n (2 * 1)
    omega
  · refine Finset.le_inf' _ _ fun x _ => ?_
    have h1 := gRec_pos n (1 + x.1)
    have h2 := gRec_pos n (cTop 1 x.1)
    omega

lemma gRec_le_gRec2 (n a : ℕ) : gRec n a ≤ gRec2 n a := by
  suffices h : ∀ k a, n - a = k → gRec n a ≤ gRec2 n a from h (n - a) a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk
    by_cases hcond : 1 ≤ a ∧ a < n
    · rw [gRec_of_lt hcond.1 hcond.2, gRec2_of_lt hcond.1 hcond.2]
      refine min_le_min ?_ ?_
      · exact Nat.add_le_add (ih (n - (a + 1)) (by omega) (a + 1) rfl)
          (ih (n - 2 * a) (by omega) (2 * a) rfl)
      · have h2mem : (⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩ :
            {x // x ∈ Finset.Icc 2 (max 2 (n - a))}) ∈
            (Finset.Icc 2 (max 2 (n - a))).attach := Finset.mem_attach _ _
        have hinf := Finset.inf'_le (f := fun x : {x // x ∈ Finset.Icc 2 (max 2 (n - a))} =>
          gRec n (a + x.1) + (∑ j ∈ Finset.range x.1, gRec n (2 * a + 2 * j + 1)) +
            gRec n (cTop a x.1)) h2mem
        dsimp only at hinf
        have hsum2 : ∑ j ∈ Finset.range 2, gRec n (2 * a + 2 * j + 1) =
            gRec n (2 * a + 1) + gRec n (2 * a + 3) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hc2 : cTop a 2 = 4 * a - 1 := by
          unfold cTop; simp
        rw [hsum2, hc2] at hinf
        have i1 := ih (n - (a + 2)) (by omega) (a + 2) rfl
        have i2 := ih (n - (2 * a + 1)) (by omega) (2 * a + 1) rfl
        have i3 := ih (n - (2 * a + 3)) (by omega) (2 * a + 3) rfl
        have i4 := ih (n - (4 * a - 1)) (by omega) (4 * a - 1) rfl
        omega
    · rw [gRec, gRec2]; simp [hcond]

lemma redD_le_gRec2 (n : ℕ) : redD n ≤ gRec2 n 1 := gRec_le_gRec2 n 1

/-! ### Exact values `zhuR 7 = 20`, `zhuR 24 = 598`, `zhuR 26 = 786` -/

lemma zhuR_seven : zhuR 7 = 20 := by
  have h4 : zhuF 7 4 = 4 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h6 : zhuF 7 6 = 2 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h3 : zhuF 7 3 = 6 := by rw [zhuF_of_lt (by omega) (by omega), h4, h6]
  have h2 : zhuF 7 2 = 10 := by rw [zhuF_of_lt (by omega) (by omega), h3, h4]
  unfold zhuR
  rw [zhuF_of_lt (by omega) (by omega), h2]

lemma zhuR_24 : zhuR 24 = 598 := by
  have h22 : zhuF 24 22 = 3 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h20 : zhuF 24 20 = 5 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h18 : zhuF 24 18 = 7 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h16 : zhuF 24 16 = 9 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h14 : zhuF 24 14 = 11 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h12 : zhuF 24 12 = 13 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h11 : zhuF 24 11 = 16 := by rw [zhuF_of_lt (by omega) (by omega), h12, h22]
  have h10 : zhuF 24 10 = 21 := by rw [zhuF_of_lt (by omega) (by omega), h11, h20]
  have h9 : zhuF 24 9 = 28 := by rw [zhuF_of_lt (by omega) (by omega), h10, h18]
  have h8 : zhuF 24 8 = 37 := by rw [zhuF_of_lt (by omega) (by omega), h9, h16]
  have h7 : zhuF 24 7 = 48 := by rw [zhuF_of_lt (by omega) (by omega), h8, h14]
  have h6 : zhuF 24 6 = 61 := by rw [zhuF_of_lt (by omega) (by omega), h7, h12]
  have h5 : zhuF 24 5 = 82 := by rw [zhuF_of_lt (by omega) (by omega), h6, h10]
  have h4 : zhuF 24 4 = 119 := by rw [zhuF_of_lt (by omega) (by omega), h5, h8]
  have h3 : zhuF 24 3 = 180 := by rw [zhuF_of_lt (by omega) (by omega), h4, h6]
  have h2 : zhuF 24 2 = 299 := by rw [zhuF_of_lt (by omega) (by omega), h3, h4]
  unfold zhuR
  rw [zhuF_of_lt (by omega) (by omega), h2]

lemma zhuR_26 : zhuR 26 = 786 := by
  have h24 : zhuF 26 24 = 3 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h22 : zhuF 26 22 = 5 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h20 : zhuF 26 20 = 7 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h18 : zhuF 26 18 = 9 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h16 : zhuF 26 16 = 11 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h14 : zhuF 26 14 = 13 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h13 : zhuF 26 13 = 14 := zhuF_upper_half (by omega) (by omega) (by omega)
  have h12 : zhuF 26 12 = 17 := by rw [zhuF_of_lt (by omega) (by omega), h13, h24]
  have h11 : zhuF 26 11 = 22 := by rw [zhuF_of_lt (by omega) (by omega), h12, h22]
  have h10 : zhuF 26 10 = 29 := by rw [zhuF_of_lt (by omega) (by omega), h11, h20]
  have h9 : zhuF 26 9 = 38 := by rw [zhuF_of_lt (by omega) (by omega), h10, h18]
  have h8 : zhuF 26 8 = 49 := by rw [zhuF_of_lt (by omega) (by omega), h9, h16]
  have h7 : zhuF 26 7 = 62 := by rw [zhuF_of_lt (by omega) (by omega), h8, h14]
  have h6 : zhuF 26 6 = 79 := by rw [zhuF_of_lt (by omega) (by omega), h7, h12]
  have h5 : zhuF 26 5 = 108 := by rw [zhuF_of_lt (by omega) (by omega), h6, h10]
  have h4 : zhuF 26 4 = 157 := by rw [zhuF_of_lt (by omega) (by omega), h5, h8]
  have h3 : zhuF 26 3 = 236 := by rw [zhuF_of_lt (by omega) (by omega), h4, h6]
  have h2 : zhuF 26 2 = 393 := by rw [zhuF_of_lt (by omega) (by omega), h3, h4]
  unfold zhuR
  rw [zhuF_of_lt (by omega) (by omega), h2]

/-! ### Theorem 2.4 parts (2), (3), and (4) -/

/-- Expansion of `zhuR n` vs `gRec2 n 1` at `m = 2`:
`gRec2 n 1 + 4 * zhuF n 7 ≤ zhuR n + ...`, yielding `gRec2 n 1 + 2 * zhuF n 24 + 2 * zhuF n 26 ≤ zhuR n`
for all `n ≥ 14`. -/
lemma gRec2_bound_at_two {n : ℕ} (hn : 5 ≤ n) :
    gRec2 n 1 ≤ 2 * (zhuF n 4 + zhuF n 5 + 2 * zhuF n 7) ∧
    zhuR n = 2 * (zhuF n 4 + zhuF n 6 + zhuF n 5 + zhuF n 8) := by
  have hg1 : gRec2 n 1 ≤ gRec2 n 2 + gRec2 n 2 := gRec2_le_step1 (by omega) (by omega)
  have hg2 : gRec2 n 2 ≤ gRec2 n 4 + gRec2 n 5 + gRec2 n 7 + gRec2 n 7 :=
    gRec2_le_step2 (by omega) (by omega)
  have hle4 := gRec2_le_zhuF n 4
  have hle5 := gRec2_le_zhuF n 5
  have hle7 := gRec2_le_zhuF n 7
  refine ⟨by omega, ?_⟩
  unfold zhuR
  rw [zhuF_of_lt (by omega) (by omega : 1 < n),
      zhuF_of_lt (by omega) (by omega : 2 < n),
      zhuF_of_lt (by omega) (by omega : 3 < n),
      zhuF_of_lt (by omega) (by omega : 4 < n)]
  simp only [Nat.reduceAdd, Nat.reduceMul]
  omega

lemma gRec2_gap_ge_14 {n : ℕ} (hn : 14 ≤ n) :
    gRec2 n 1 + 2 * (zhuF n 24 + zhuF n 26) ≤ zhuR n := by
  obtain ⟨hg, hr⟩ := gRec2_bound_at_two (by omega : 5 ≤ n)
  have h6 : zhuF n 6 = zhuF n 7 + zhuF n 12 := zhuF_of_lt (by omega) (by omega)
  have h7 : zhuF n 7 = zhuF n 8 + zhuF n 14 := zhuF_of_lt (by omega) (by omega)
  have h12 : zhuF n 12 = zhuF n 13 + zhuF n 24 := zhuF_of_lt (by omega) (by omega)
  have h13 : zhuF n 13 = zhuF n 14 + zhuF n 26 := zhuF_of_lt (by omega) (by omega)
  omega

lemma thm_zhu_part2 :
    redD 7 ≤ 18 ∧ zhuR 7 = 20 ∧
      ∀ n : ℕ, (n = 7 ∨ 9 ≤ n) → redD n ≤ gRec2 n 1 ∧ gRec2 n 1 < zhuR n := by
  have hg7 : gRec2 7 1 ≤ 18 := by
    have h1 := (gRec2_bound_at_two (n := 7) (by omega)).1
    have h4 : zhuF 7 4 = 4 := zhuF_upper_half (by omega) (by omega) (by omega)
    have h5 : zhuF 7 5 = 3 := zhuF_upper_half (by omega) (by omega) (by omega)
    have h7 : zhuF 7 7 = 1 := zhuF_of_ge le_rfl
    omega
  refine ⟨le_trans (redD_le_gRec2 7) hg7, zhuR_seven, fun n hn => ⟨redD_le_gRec2 n, ?_⟩⟩
  rcases hn with rfl | h9
  · rw [zhuR_seven]; omega
  · by_cases h14 : 14 ≤ n
    · have hgap := gRec2_gap_ge_14 h14
      have hpos := zhuF_pos n 24
      omega
    · by_cases h13 : n = 13
      · subst h13
        obtain ⟨hg, hr⟩ := gRec2_bound_at_two (n := 13) (by omega)
        have h6 : zhuF 13 6 = zhuF 13 7 + zhuF 13 12 := zhuF_of_lt (by omega) (by omega)
        have h7 : zhuF 13 7 = zhuF 13 8 + zhuF 13 14 := zhuF_of_lt (by omega) (by omega)
        have h12 : zhuF 13 12 = 2 := zhuF_upper_half (by omega) (by omega) (by omega)
        have h14' : zhuF 13 14 = 1 := zhuF_of_ge (by omega)
        omega
      · by_cases h12 : n = 12
        · subst h12
          have hg1 : gRec2 12 1 ≤ gRec2 12 2 + gRec2 12 2 :=
            gRec2_le_step1 (by omega) (by omega)
          have hg2 : gRec2 12 2 ≤ gRec2 12 3 + gRec2 12 4 :=
            gRec2_le_step1 (by omega) (by omega)
          have hg3 : gRec2 12 3 ≤ gRec2 12 4 + gRec2 12 6 :=
            gRec2_le_step1 (by omega) (by omega)
          have hg4 : gRec2 12 4 ≤ zhuF 12 6 + zhuF 12 9 + zhuF 12 11 + zhuF 12 15 := by
            have h : gRec2 12 4 ≤ gRec2 12 6 + gRec2 12 9 + gRec2 12 11 + gRec2 12 15 :=
              gRec2_le_step2 (by omega) (by omega)
            have a1 := gRec2_le_zhuF 12 6; have a2 := gRec2_le_zhuF 12 9
            have a3 := gRec2_le_zhuF 12 11; have a4 := gRec2_le_zhuF 12 15
            omega
          have hle6 := gRec2_le_zhuF 12 6
          have hr : zhuR 12 = 4 * zhuF 12 4 + 2 * zhuF 12 6 := by
            unfold zhuR
            rw [zhuF_of_lt (by omega) (by omega : 1 < 12),
                zhuF_of_lt (by omega) (by omega : 2 < 12),
                zhuF_of_lt (by omega) (by omega : 3 < 12)]
            simp only [Nat.reduceAdd, Nat.reduceMul]
            omega
          have hf4 : zhuF 12 4 = zhuF 12 6 + zhuF 12 10 + zhuF 12 9 + zhuF 12 16 := by
            rw [zhuF_of_lt (by omega) (by omega : 4 < 12),
                zhuF_of_lt (by omega) (by omega : 5 < 12),
                zhuF_of_lt (by omega) (by omega : 8 < 12)]
            simp only [Nat.reduceAdd, Nat.reduceMul]
            omega
          have h10 : zhuF 12 10 = 3 := zhuF_upper_half (by omega) (by omega) (by omega)
          have h11 : zhuF 12 11 = 2 := zhuF_upper_half (by omega) (by omega) (by omega)
          have h15 : zhuF 12 15 = 1 := zhuF_of_ge (by omega)
          have h16 : zhuF 12 16 = 1 := zhuF_of_ge (by omega)
          omega
        · -- `n ∈ {9, 10, 11}`
          have hn11 : n ≤ 11 := by omega
          have hg1 : gRec2 n 1 ≤ gRec2 n 2 + gRec2 n 2 := gRec2_le_step1 (by omega) (by omega)
          have hg2 : gRec2 n 2 ≤ gRec2 n 3 + gRec2 n 4 := gRec2_le_step1 (by omega) (by omega)
          have hg3 : gRec2 n 3 ≤ zhuF n 5 + zhuF n 7 + zhuF n 9 + zhuF n 11 := by
            have h : gRec2 n 3 ≤ gRec2 n 5 + gRec2 n 7 + gRec2 n 9 + gRec2 n 11 :=
              gRec2_le_step2 (by omega) (by omega)
            have a1 := gRec2_le_zhuF n 5; have a2 := gRec2_le_zhuF n 7
            have a3 := gRec2_le_zhuF n 9; have a4 := gRec2_le_zhuF n 11
            omega
          have hle4 := gRec2_le_zhuF n 4
          have hr : zhuR n = 2 * (zhuF n 3 + zhuF n 4) := by
            unfold zhuR
            rw [zhuF_of_lt (by omega) (by omega : 1 < n),
                zhuF_of_lt (by omega) (by omega : 2 < n)]
            simp only [Nat.reduceAdd, Nat.reduceMul]
            omega
          have hf3 : zhuF n 3 = zhuF n 5 + zhuF n 8 + zhuF n 7 + zhuF n 12 := by
            rw [zhuF_of_lt (by omega) (by omega : 3 < n),
                zhuF_of_lt (by omega) (by omega : 4 < n),
                zhuF_of_lt (by omega) (by omega : 6 < n)]
            simp only [Nat.reduceAdd, Nat.reduceMul]
            omega
          have h8 : zhuF n 8 = zhuF n 9 + zhuF n 16 := zhuF_of_lt (by omega) (by omega)
          have h11' : zhuF n 11 = 1 := zhuF_of_ge hn11
          have h12' : zhuF n 12 = 1 := zhuF_of_ge (by omega)
          have h16' : zhuF n 16 = 1 := zhuF_of_ge (by omega)
          omega

lemma thm_zhu_part3 :
    ∀ n : ℕ, 26 ≤ n → redD n ≤ gRec2 n 1 ∧
      ((gRec2 n 1 : ℝ)) ≤ (1 - (692 : ℝ) / 117507) * (zhuR n : ℝ) := by
  intro n hn
  refine ⟨redD_le_gRec2 n, ?_⟩
  have hgap : (gRec2 n 1 : ℝ) + 2 * ((zhuF n 24 : ℝ) + (zhuF n 26 : ℝ)) ≤ (zhuR n : ℝ) := by
    exact_mod_cast gRec2_gap_ge_14 (by omega : 14 ≤ n)
  have h24 : (zhuR n : ℝ) ≤ 598 * (zhuF n 24 : ℝ) := by
    have h := zhuR_le_mul (M := 24) (by omega) (by omega : 24 ≤ n)
    rw [zhuR_24] at h
    exact_mod_cast h
  have h26 : (zhuR n : ℝ) ≤ 786 * (zhuF n 26 : ℝ) := by
    have h := zhuR_le_mul (M := 26) (by omega) hn
    rw [zhuR_26] at h
    exact_mod_cast h
  linarith

/-- Discrete Abel summation identity on `Finset.Icc M Kmax`. -/
lemma abel_sum_Icc (c f : ℕ → ℝ) (M : ℕ) :
    ∀ d : ℕ,
      ∑ l ∈ Finset.Icc M (M + d), c l * f l =
        (∑ l ∈ Finset.Icc M (M + d), c l) * f (M + d) +
          ∑ K ∈ Finset.Ico M (M + d), (∑ l ∈ Finset.Icc M K, c l) * (f K - f (K + 1)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc M (M + (d + 1)) = insert (M + d + 1) (Finset.Icc M (M + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotIcc : M + d + 1 ∉ Finset.Icc M (M + d) := by simp
    have hIco : Finset.Ico M (M + (d + 1)) = insert (M + d) (Finset.Ico M (M + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotIco : M + d ∉ Finset.Ico M (M + d) := by simp
    rw [hIcc, Finset.sum_insert hnotIcc, ih, Finset.sum_insert hnotIcc,
      hIco, Finset.sum_insert hnotIco]
    have heq : M + (d + 1) = M + d + 1 := by omega
    rw [heq]
    ring

lemma thm_zhu_part4 :
    ∀ (M Kmax : ℕ) (A B : ℕ → ℕ) (lam : ℝ), 2 ≤ M → M ≤ Kmax → 0 < lam →
      (∀ n, M ≤ n → zhuR n = ∑ l ∈ Finset.Icc M Kmax, A l * zhuF n l) →
      (∀ n, M ≤ n → gRec2 n 1 ≤ ∑ l ∈ Finset.Icc M Kmax, B l * zhuF n l) →
      (∀ K ∈ Finset.Icc M Kmax,
        ((∑ l ∈ Finset.Icc M K, B l : ℕ) : ℝ) ≤ lam * ((∑ l ∈ Finset.Icc M K, A l : ℕ) : ℝ)) →
      ∀ n, M ≤ n → (redD n : ℝ) ≤ lam * (zhuR n : ℝ) := by
  intro M Kmax A B lam hM hMK _hlam hA hB hcert n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK
  let c : ℕ → ℝ := fun l => lam * (A l : ℝ) - (B l : ℝ)
  let f : ℕ → ℝ := fun l => (zhuF n l : ℝ)
  have hprefix_nn : ∀ K ∈ Finset.Icc M (M + d), 0 ≤ ∑ l ∈ Finset.Icc M K, c l := by
    intro K hK
    have h1 := hcert K hK
    simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum] at h1 ⊢
    linarith
  have hab := abel_sum_Icc c f M d
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc M (M + d), c l * f l := by
    rw [hab]
    refine add_nonneg (mul_nonneg (hprefix_nn (M + d) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun K hK => ?_
    have hK' := Finset.mem_Ico.mp hK
    refine mul_nonneg (hprefix_nn K (Finset.mem_Icc.mpr ⟨hK'.1, by omega⟩)) ?_
    have hanti : zhuF n (K + 1) ≤ zhuF n K := zhuF_antitone_step (by omega)
    have hanti_r : (zhuF n (K + 1) : ℝ) ≤ (zhuF n K : ℝ) := by exact_mod_cast hanti
    dsimp only [f]; linarith
  have hA_r : (zhuR n : ℝ) = ∑ l ∈ Finset.Icc M (M + d), (A l : ℝ) * (zhuF n l : ℝ) := by
    have := hA n hn; exact_mod_cast this
  have hB_r : (gRec2 n 1 : ℝ) ≤ ∑ l ∈ Finset.Icc M (M + d), (B l : ℝ) * (zhuF n l : ℝ) := by
    have := hB n hn; exact_mod_cast this
  have hred_r : (redD n : ℝ) ≤ (gRec2 n 1 : ℝ) := by exact_mod_cast redD_le_gRec2 n
  have hdiff_eq : ∑ l ∈ Finset.Icc M (M + d), c l * f l =
      lam * (zhuR n : ℝ) - ∑ l ∈ Finset.Icc M (M + d), (B l : ℝ) * (zhuF n l : ℝ) := by
    rw [hA_r, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by dsimp only [c, f]; ring
  linarith

end ZhuProof

end GoodBox
