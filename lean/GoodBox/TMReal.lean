import GoodBox.TMLam

/-!
# Section 6: Binary real values `realVal` and anti-periodic words `binAntiWord`

Connects bi-infinite anti-periodic binary words with circular distances on `ZMod (2^d + 1)`:
* `realVal W = ∑' i, (if W i then 2^{-(i+1)} else 0)`: complementation, shift-by-1, and
  monotonicity with respect to `rayLexLe` on anti-periodic words;
* `binAntiWord d u` (`1 ≤ u ≤ 2^d`): anti-periodic word with `realVal = u / (2^d + 1)`,
  `binAntiWord (2^k) (tmVal k + 1) = tmWord k`, shift-modulo formula, and `circDist_binAntiWord`.
-/

namespace GoodBox

namespace TMProof

/-- The binary real value `0.W = ∑_{i=0}^∞ W_i 2^{-(i+1)}` of a bi-infinite word `W`. -/
noncomputable def realVal (W : ℤ → Bool) : ℝ :=
  ∑' i : ℕ, if W (i : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1) else 0

theorem summable_realVal (W : ℤ → Bool) :
    Summable fun i : ℕ => if W (i : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1) else 0 :=
  Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
    (fun _ => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow_succ

theorem realVal_comp (W : ℤ → Bool) : realVal (wordComp W) = 1 - realVal W := by
  have hsum : realVal (wordComp W) + realVal W = 1 := by
    unfold realVal
    rw [← (summable_realVal (wordComp W)).tsum_add (summable_realVal W), ← tsum_inv_two_pow_succ]
    refine tsum_congr fun i => ?_
    unfold wordComp
    cases W (i : ℤ) <;> simp
  linarith

theorem realVal_shift_one (W : ℤ → Bool) :
    realVal (wordShift W 1) = 2 * realVal W - (if W 0 then 1 else 0) := by
  unfold realVal
  rw [(summable_realVal W).tsum_eq_zero_add]
  have htail : 2 * (∑' i : ℕ, if W ((i + 1 : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1 + 1) else 0) =
      ∑' i : ℕ, if wordShift W 1 (i : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    unfold wordShift
    rw [Nat.cast_add, Nat.cast_one]
    split_ifs
    · rw [pow_succ' (2 : ℝ)⁻¹ (i + 1), ← mul_assoc]; norm_num
    · simp
  rw [mul_add, htail, Nat.cast_zero]
  cases W 0 <;> norm_num

theorem realVal_lt_of_rayLexLt {W₁ W₂ : ℤ → Bool} {d : ℕ}
    (h1 : wordShift W₁ (d : ℤ) = wordComp W₁)
    (hlt : rayLexLt W₁ W₂) : realVal W₁ < realVal W₂ := by
  obtain ⟨n, hmin, hW1n, hW2n⟩ := hlt
  set P : ℝ := ∑ i ∈ Finset.range n, if W₁ (i : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1) else 0
  set T₁ : ℝ := ∑' m : ℕ, if W₁ ((m + (n + 1) : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1) else 0
  set T₂ : ℝ := ∑' m : ℕ, if W₂ ((m + (n + 1) : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1) else 0
  have hV1 : realVal W₁ = P + T₁ := by
    rw [realVal, ← (summable_realVal W₁).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ, hW1n]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rfl
  have hV2 : realVal W₂ = P + ((2 : ℝ)⁻¹) ^ (n + 1) + T₂ := by
    rw [realVal, ← (summable_realVal W₂).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ, hW2n,
      ite_eq_left rfl]
    congr 2
    exact Finset.sum_congr rfl fun m hm => by rw [hmin m (Finset.mem_range.1 hm)]
  have hex_false : ∃ m₀ : ℕ, W₁ ((m₀ + (n + 1) : ℕ) : ℤ) = false := by
    cases h0 : W₁ ((n + 1 : ℕ) : ℤ)
    · exact ⟨0, by simpa only [zero_add] using h0⟩
    · refine ⟨d, ?_⟩
      have h := congrFun h1 ((n + 1 : ℕ) : ℤ)
      unfold wordShift wordComp at h
      rw [Nat.cast_add, add_comm (d : ℤ), h, h0]; rfl
  obtain ⟨m₀, hm₀⟩ := hex_false
  have hT1_lt : T₁ < ((2 : ℝ)⁻¹) ^ (n + 1) := by
    have hsum1 : Summable fun m : ℕ =>
        if W₁ ((m + (n + 1) : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1) else 0 :=
      (summable_nat_add_iff
        (f := fun i : ℕ => if W₁ (i : ℤ) then ((2 : ℝ)⁻¹) ^ (i + 1) else 0) (n + 1)).2
        (summable_realVal W₁)
    have hsum2 : Summable fun m : ℕ => ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1) :=
      (summable_nat_add_iff (f := fun i : ℕ => ((2 : ℝ)⁻¹) ^ (i + 1)) (n + 1)).2
        summable_inv_two_pow_succ
    have hdom : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1)) = ((2 : ℝ)⁻¹) ^ (n + 1) := by
      have hfn : (fun m : ℕ => ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1)) =
          fun m => ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ (m + 1) := by
        ext m; rw [← pow_add, show n + 1 + (m + 1) = m + (n + 1) + 1 by omega]
      rw [hfn, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
    have hdiff_pos : 0 < (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ (m + (n + 1) + 1)) - T₁ := by
      rw [← hsum2.tsum_sub hsum1]
      have hm0_pos : 0 < ((2 : ℝ)⁻¹) ^ (m₀ + (n + 1) + 1) -
          (if W₁ ((m₀ + (n + 1) : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (m₀ + (n + 1) + 1) else 0) := by
        rw [hm₀]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]; positivity
      refine lt_of_lt_of_le hm0_pos ((hsum2.sub hsum1).le_tsum m₀ fun m _ => ?_)
      split_ifs <;> [linarith; (rw [sub_zero]; positivity)]
    linarith
  have hT2_ge : 0 ≤ T₂ := tsum_nonneg fun _ => by split_ifs <;> positivity
  linarith

theorem realVal_le_of_rayLexLe {W₁ W₂ : ℤ → Bool} {d : ℕ}
    (h1 : wordShift W₁ (d : ℤ) = wordComp W₁) (hle : rayLexLe W₁ W₂) :
    realVal W₁ ≤ realVal W₂ := by
  rcases hle with heq | hlt
  · exact le_of_eq (tsum_congr fun i => by rw [heq i])
  · exact (realVal_lt_of_rayLexLt h1 hlt).le

theorem realVal_bounds_of_anti {W : ℤ → Bool} {d : ℕ}
    (hanti : wordShift W (d : ℤ) = wordComp W) :
    0 < realVal W ∧ realVal W < 1 ∧
      (W 0 = false → realVal W < 1 / 2) ∧ (W 0 = true → 1 / 2 < realVal W) := by
  have hpos : ∀ V : ℤ → Bool, wordShift V (d : ℤ) = wordComp V → 0 < realVal V := by
    intro V hV
    have hex : ∃ n : ℕ, V (n : ℤ) = true := by
      cases h0 : V 0
      · refine ⟨d, ?_⟩
        have h := congrFun hV 0
        unfold wordShift wordComp at h
        rw [zero_add] at h
        rw [h, h0]; rfl
      · exact ⟨0, h0⟩
    obtain ⟨n, hn⟩ := hex
    have hlt : 0 < (if V (n : ℤ) then ((2 : ℝ)⁻¹) ^ (n + 1) else 0) := by
      rw [hn, ite_eq_left rfl]; positivity
    exact lt_of_lt_of_le hlt
      ((summable_realVal V).le_tsum n fun _ _ => by split_ifs <;> positivity)
  have hWpos : 0 < realVal W := hpos W hanti
  have hWcomp_anti : wordShift (wordComp W) (d : ℤ) = wordComp (wordComp W) := by
    rw [wordShift_comp, hanti]
  have hWlt1 : realVal W < 1 := by linarith [hpos (wordComp W) hWcomp_anti, realVal_comp W]
  have hshift_anti : wordShift (wordShift W 1) (d : ℤ) = wordComp (wordShift W 1) := by
    rw [wordShift_add, add_comm, ← wordShift_add, hanti, wordShift_comp]
  have hsh_pos : 0 < realVal (wordShift W 1) := hpos _ hshift_anti
  have hsh_lt1 : realVal (wordShift W 1) < 1 := by
    have hsc : wordShift (wordComp (wordShift W 1)) (d : ℤ) =
        wordComp (wordComp (wordShift W 1)) := by
      rw [wordShift_comp, hshift_anti]
    linarith [hpos _ hsc, realVal_comp (wordShift W 1)]
  refine ⟨hWpos, hWlt1, fun h0 => ?_, fun h1 => ?_⟩
  · have := realVal_shift_one W; rw [h0] at this; simp at this; linarith
  · have := realVal_shift_one W; rw [h1] at this; simp at this; linarith

/-- Bitwise binary-sum identity: `∑_{i < d} (if testBit x i then 2^i else 0) = x` for `x < 2^d`. -/
theorem sum_testBit_pow : ∀ (d x : ℕ), x < 2 ^ d →
    (∑ i ∈ Finset.range d, if Nat.testBit x i then 2 ^ i else 0) = x
  | 0, x, hx => by simp; omega
  | d + 1, x, hx => by
      rw [Finset.sum_range_succ']
      have hdiv : x / 2 < 2 ^ d := by rw [pow_succ'] at hx; omega
      have hrec : (∑ i ∈ Finset.range d, if Nat.testBit x (i + 1) then 2 ^ (i + 1) else 0) =
          2 * (x / 2) := by
        have heq : (∑ i ∈ Finset.range d, if Nat.testBit x (i + 1) then 2 ^ (i + 1) else 0) =
            2 * ∑ i ∈ Finset.range d, if Nat.testBit (x / 2) i then 2 ^ i else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.testBit_succ]
          split_ifs
          · rw [pow_succ']
          · simp
        rw [heq, sum_testBit_pow d (x / 2) hdiv]
      rw [hrec, pow_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

theorem testBit_sum_pow (f : ℕ → Bool) :
    ∀ (d j : ℕ), j < d →
      Nat.testBit (∑ i ∈ Finset.range d, if f i then 2 ^ i else 0) j = f j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, j, hj => by
      rw [Finset.sum_range_succ', pow_zero]
      set S := ∑ i ∈ Finset.range d, if f (i + 1) then 2 ^ i else 0
      have hsum : (∑ i ∈ Finset.range d, if f (i + 1) then 2 ^ (i + 1) else 0) = 2 * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [pow_succ']
        · simp
      rw [hsum]
      rcases j with _ | j
      · rw [Nat.testBit_zero]; cases f 0 <;> simp
      · rw [Nat.testBit_succ]
        have hdiv : (2 * S + if f 0 then 1 else 0) / 2 = S := by
          cases f 0
          · simp
          · simp; omega
        rw [hdiv]
        exact testBit_sum_pow (fun i => f (i + 1)) d j (by omega)

/-- The anti-periodic binary word `W = (w w̄)^∞` associated to `u ∈ {1, …, 2^d}`. -/
def binAntiWord (d u : ℕ) : ℤ → Bool :=
  fun i =>
    let m := (i % (2 * (d : ℤ))).toNat
    if m < d then Nat.testBit (u - 1) (d - 1 - m)
    else !(Nat.testBit (u - 1) (d - 1 - (m - d)))

theorem wordShift_binAntiWord_anti {d u : ℕ} (hd : 1 ≤ d) :
    wordShift (binAntiWord d u) (d : ℤ) = wordComp (binAntiWord d u) := by
  ext i
  unfold wordShift wordComp binAntiWord
  dsimp only
  have h2d : (0 : ℤ) < 2 * (d : ℤ) := by omega
  set r := i % (2 * (d : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg i h2d.ne'
  have hr1 : r < 2 * (d : ℤ) := Int.emod_lt_of_pos i h2d
  have hmod : (i + (d : ℤ)) % (2 * (d : ℤ)) = if r < (d : ℤ) then r + (d : ℤ) else r - (d : ℤ) := by
    have hq : i = (2 * (d : ℤ)) * (i / (2 * (d : ℤ))) + r := (Int.mul_ediv_add_emod i _).symm
    split_ifs with hlt
    · conv_lhs => rw [hq, add_assoc, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have heq : i + (d : ℤ) = (2 * (d : ℤ)) * (i / (2 * (d : ℤ)) + 1) + (r - (d : ℤ)) := by
        linarith
      rw [heq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  by_cases hlt : r < (d : ℤ)
  · rw [ite_eq_left hlt]
    have hm1 : r.toNat < d := by omega
    have hm2 : ¬ (r + (d : ℤ)).toNat < d := by omega
    have hsub : (r + (d : ℤ)).toNat - d = r.toNat := by omega
    rw [ite_eq_left hm1, ite_eq_right hm2, hsub]
  · rw [ite_eq_right hlt]
    have hm1 : ¬ r.toNat < d := by omega
    have hm2 : (r - (d : ℤ)).toNat < d := by omega
    have hsub : (r - (d : ℤ)).toNat = r.toNat - d := by omega
    rw [ite_eq_right hm1, ite_eq_left hm2, hsub, Bool.not_not]

theorem realVal_binAntiWord {d u : ℕ} (hd : 1 ≤ d) (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ d) :
    realVal (binAntiWord d u) = (u : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) := by
  set W := binAntiWord d u
  have hanti : wordShift W (d : ℤ) = wordComp W := wordShift_binAntiWord_anti hd
  have hsplit := (summable_realVal W).sum_add_tsum_nat_add d
  have hfirst : (∑ m ∈ Finset.range d, if W (m : ℤ) then ((2 : ℝ)⁻¹) ^ (m + 1) else 0) =
      ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [eq_div_iff h2d.ne', Finset.sum_mul]
    have hnat : (∑ m ∈ Finset.range d, if Nat.testBit (u - 1) (d - 1 - m) then 2 ^ (d - 1 - m) else 0) =
        u - 1 := by
      rw [Finset.sum_range_reflect (fun i => if Nat.testBit (u - 1) i then 2 ^ i else 0) d]
      exact sum_testBit_pow d (u - 1) (by omega)
    rw [← hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m < d := Finset.mem_range.1 hm
    have hWm : W (m : ℤ) = Nat.testBit (u - 1) (d - 1 - m) := by
      unfold W binAntiWord; dsimp only
      have hlt : (m : ℤ) < 2 * (d : ℤ) := by omega
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg m) hlt, Int.toNat_natCast, ite_eq_left hmd]
    rw [hWm]
    split_ifs
    · rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, inv_mul_eq_div, div_eq_iff (by positivity),
        ← pow_add, show d - 1 - m + (m + 1) = d by omega]
    · simp
  have htail : (∑' j : ℕ, if W ((j + d : ℕ) : ℤ) then ((2 : ℝ)⁻¹) ^ (j + d + 1) else 0) =
      ((2 : ℝ)⁻¹) ^ d * (1 - realVal W) := by
    rw [← realVal_comp W, ← hanti]
    unfold realVal
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    unfold wordShift
    rw [Nat.cast_add]
    split_ifs
    · rw [← pow_add, show d + (j + 1) = j + d + 1 by omega]
    · simp
  have heq : realVal W = ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ d + ((2 : ℝ)⁻¹) ^ d * (1 - realVal W) := by
    conv_lhs => rw [realVal, ← hsplit]
    rw [hfirst, htail]
  have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by rw [Nat.cast_sub hu1, Nat.cast_one]
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hden : (0 : ℝ) < ((2 ^ d + 1 : ℕ) : ℝ) := by positivity
  rw [eq_div_iff hden.ne']
  rw [hu_cast, inv_pow] at heq
  have hmul := congrArg (fun x : ℝ => x * (2 : ℝ) ^ d) heq
  rw [add_mul, div_mul_cancel₀ _ h2d.ne', mul_comm (((2 : ℝ) ^ d)⁻¹), mul_assoc,
    inv_mul_cancel₀ h2d.ne', mul_one] at hmul
  push_cast
  linarith

theorem binAntiWord_tmVal (k : ℕ) : binAntiWord (2 ^ k) (tmVal k + 1) = tmWord k := by
  ext i
  unfold binAntiWord tmWord
  dsimp only
  have hpow : (2 * ((2 ^ k : ℕ) : ℤ)) = 2 * (2 ^ k : ℤ) := by push_cast; rfl
  rw [hpow, Nat.add_sub_cancel]
  set m := (i % (2 * (2 ^ k : ℤ))).toNat
  have htest : ∀ r < 2 ^ k, Nat.testBit (tmVal k) (2 ^ k - 1 - r) = tmBit r := by
    intro r hr
    have htm : tmVal k = ∑ j ∈ Finset.range (2 ^ k),
        if tmBit (2 ^ k - 1 - j) then 2 ^ j else 0 := by
      unfold tmVal
      rw [← Finset.sum_range_reflect (fun j => if tmBit (2 ^ k - 1 - j) then 2 ^ j else 0) (2 ^ k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < 2 ^ k := Finset.mem_range.1 hj
      have heq : 2 ^ k - 1 - (2 ^ k - 1 - j) = j := by omega
      rw [heq]
    rw [htm, testBit_sum_pow (fun j => tmBit (2 ^ k - 1 - j)) (2 ^ k) (2 ^ k - 1 - r) (by omega)]
    congr 1; omega
  by_cases hm : m < 2 ^ k
  · rw [ite_eq_left hm, ite_eq_left hm, htest m hm]
  · have hm_lt : m < 2 * 2 ^ k := by
      have h2k : (0 : ℤ) < 2 * (2 ^ k : ℤ) := by positivity
      have h1 := Int.emod_nonneg i h2k.ne'
      have h2 := Int.emod_lt_of_pos i h2k
      dsimp only [m]; omega
    rw [ite_eq_right hm, ite_eq_right hm, htest (m - 2 ^ k) (by omega)]

theorem realVal_tmWord (k : ℕ) :
    realVal (tmWord k) = ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ) := by
  rw [← binAntiWord_tmVal k]
  exact realVal_binAntiWord Nat.one_le_two_pow (Nat.succ_pos _) (tmVal_lt_two_pow k)

theorem realVal_wordShift_binAntiWord {d u : ℕ} (hd : 1 ≤ d) (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ d) :
    ∀ j : ℕ, realVal (wordShift (binAntiWord d u) (j : ℤ)) =
      (((2 ^ j * u) % (2 ^ d + 1) : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) := by
  set N : ℕ := 2 ^ d + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  intro j
  induction j with
  | zero =>
    have hw0 : wordShift (binAntiWord d u) (0 : ℤ) = binAntiWord d u := by
      ext i; unfold wordShift; rw [add_zero]
    rw [Nat.cast_zero, hw0, pow_zero, one_mul, Nat.mod_eq_of_lt (by omega : u < N)]
    exact realVal_binAntiWord hd hu1 hu2
  | succ j ih =>
    set Wj := wordShift (binAntiWord d u) (j : ℤ)
    have hWj_anti : wordShift Wj (d : ℤ) = wordComp Wj := by
      dsimp only [Wj]; rw [wordShift_add, add_comm, ← wordShift_add, wordShift_binAntiWord_anti hd,
        wordShift_comp]
    obtain ⟨hpos, hlt1, hfalse, htrue⟩ := realVal_bounds_of_anti hWj_anti
    set v : ℕ := (2 ^ j * u) % N
    have hsh : wordShift (binAntiWord d u) ((j + 1 : ℕ) : ℤ) = wordShift Wj 1 := by
      dsimp only [Wj]; rw [wordShift_add, Nat.cast_add, Nat.cast_one]
    have hmod : (2 ^ (j + 1) * u) % N = (2 * v) % N := by
      rw [pow_succ', mul_assoc, Nat.mul_mod, Nat.mul_mod 2 v N,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < N))]
    rw [hsh, realVal_shift_one Wj, ih, hmod]
    cases h0 : Wj 0
    · have hlt : (v : ℝ) / (N : ℝ) < 1 / 2 := by rw [← ih]; exact hfalse h0
      have h2v : 2 * v < N := by
        have : (2 * v : ℝ) < (N : ℝ) := by rw [div_lt_iff₀ hNpos] at hlt; linarith
        exact_mod_cast this
      rw [Nat.mod_eq_of_lt h2v, Nat.cast_mul, Nat.cast_ofNat]
      simp [mul_div_assoc']
    · have hgt : 1 / 2 < (v : ℝ) / (N : ℝ) := by rw [← ih]; exact htrue h0
      have hv_lt : v < N := Nat.mod_lt _ (by omega)
      have h2v : N < 2 * v := by
        have : (N : ℝ) < (2 * v : ℝ) := by rw [lt_div_iff₀ hNpos] at hgt; linarith
        exact_mod_cast this
      have hmod2 : (2 * v) % N = 2 * v - N := by
        have hlt2 : 2 * v - N < N := by omega
        have heq : 2 * v = N * 1 + (2 * v - N) := by omega
        conv_lhs => rw [heq, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hlt2
      rw [hmod2, Nat.cast_sub (by omega : N ≤ 2 * v), Nat.cast_mul, Nat.cast_ofNat]
      simp only [ite_true]
      field_simp

theorem circDist_binAntiWord {d u : ℕ} (hd : 1 ≤ d) (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ d) (j : ℕ) :
    let N := 2 ^ d + 1
    let W := binAntiWord d u
    let r : ℕ := if wordShift W (j : ℤ) 0 = false then j else j + d
    wordShift W (r : ℤ) 0 = false ∧
    (circDist N ((2 ^ j * u : ℕ) : ZMod N) 0 : ℝ) / (N : ℝ) = realVal (wordShift W (r : ℤ)) := by
  intro N W r
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hW_anti : wordShift (wordShift W (j : ℤ)) (d : ℤ) = wordComp (wordShift W (j : ℤ)) := by
    rw [wordShift_add, add_comm, ← wordShift_add, wordShift_binAntiWord_anti hd, wordShift_comp]
  obtain ⟨hpos, hlt1, hfalse, htrue⟩ := realVal_bounds_of_anti hW_anti
  have hval_j := realVal_wordShift_binAntiWord hd hu1 hu2 j
  set v : ℕ := (2 ^ j * u) % N
  have hv_pos : 1 ≤ v := by
    have : (0 : ℝ) < (v : ℝ) := by
      have h1 : (0 : ℝ) < (v : ℝ) / (N : ℝ) := hval_j ▸ hpos
      exact (div_pos_iff_of_pos_right hNpos).1 h1
    have hv0 : 0 < v := by exact_mod_cast this
    omega
  have hv_lt : v < N := Nat.mod_lt _ (by omega)
  have _ : NeZero N := ⟨by omega⟩
  set z : ZMod N := ((2 ^ j * u : ℕ) : ZMod N)
  have hz_val : z.val = v := ZMod.val_natCast (n := N) (2 ^ j * u)
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hz_val; omega
  have hneg_val : (-z).val = N - v := by rw [ZMod.neg_val, ite_eq_right hz_ne, hz_val]
  have hcd : circDist N z 0 = min v (N - v) := by
    unfold circDist; rw [sub_zero, zero_sub, hz_val, hneg_val]
  cases h0 : wordShift W (j : ℤ) 0
  · have hr : r = j := by dsimp only [r]; rw [h0]; rfl
    rw [hr]
    refine ⟨h0, ?_⟩
    have hlt : (v : ℝ) / (N : ℝ) < 1 / 2 := by rw [← hval_j]; exact hfalse h0
    have hv_le : v ≤ N - v := by
      have : (2 * v : ℝ) < (N : ℝ) := by rw [div_lt_iff₀ hNpos] at hlt; linarith
      have : 2 * v < N := by exact_mod_cast this
      omega
    rw [hcd, min_eq_left hv_le, hval_j]
  · have hr : r = j + d := by dsimp only [r]; rw [h0]; rfl
    rw [hr]
    have hcomp : wordShift W ((j + d : ℕ) : ℤ) = wordComp (wordShift W (j : ℤ)) := by
      rw [Nat.cast_add, ← wordShift_add, hW_anti]
    have hr0 : wordShift W ((j + d : ℕ) : ℤ) 0 = false := by
      rw [hcomp]; unfold wordComp; rw [h0]; rfl
    refine ⟨hr0, ?_⟩
    have hgt : 1 / 2 < (v : ℝ) / (N : ℝ) := by rw [← hval_j]; exact htrue h0
    have hv_ge : N - v ≤ v := by
      have : (N : ℝ) < (2 * v : ℝ) := by rw [lt_div_iff₀ hNpos] at hgt; linarith
      have : N < 2 * v := by exact_mod_cast this
      omega
    rw [hcd, min_eq_right hv_ge, hcomp, realVal_comp, hval_j, Nat.cast_sub hv_lt.le]
    field_simp
    dsimp only [N]; ring

end TMProof

end GoodBox
