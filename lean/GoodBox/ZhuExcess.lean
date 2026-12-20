import GoodBox.ZhuMain

/-!
# Section 2 (Corollary 2.5): doubly-exponential improvement in the capacity excess

Proves `GoodBox.cor_zhu_excess_of`, showing that `e(d) / e(r) > 2^{r - d}` for all `2 ≤ d < r`,
and combining with Theorem 2.4 to obtain the doubly-exponential gain in `(Θ(\overline{C}_{2n+1}) - 2) / e(r_n)`.
-/

namespace GoodBox

namespace ZhuProof

lemma nat_le_two_pow : ∀ d : ℕ, d ≤ 2 ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]; omega

lemma bernoulli_strict {a : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, 2 ≤ k → 1 + (k : ℝ) * a < (1 + a) ^ k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    push_cast
    nlinarith
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : 1 + ((2 + m : ℕ) : ℝ) * a < (1 + a) ^ (2 + m) := h1
    have h3 : (1 + ((2 + m : ℕ) : ℝ) * a) * (1 + a) < (1 + a) ^ (2 + m) * (1 + a) :=
      mul_lt_mul_of_pos_right h2 (by linarith)
    have h4 : (1 + a) ^ (2 + (m + 1)) = (1 + a) ^ (2 + m) * (1 + a) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ]
    rw [h4]
    have h5 : ((2 + (m + 1) : ℕ) : ℝ) = ((2 + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h5]
    nlinarith [sq_nonneg a]

lemma exp_le_one_add_add_sq {u : ℝ} (hu1 : u ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hpos : 0 < 1 - u / 2 := by linarith
  have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    have := Real.add_one_le_exp (-(u / 2)); linarith
  have hsq : (1 - u / 2) ^ 2 ≤ Real.exp (-u) := by
    have hmul := mul_le_mul h1 h1 (le_of_lt hpos) (Real.exp_nonneg _)
    rw [← sq, ← Real.exp_add] at hmul
    have hneg : -(u / 2) + -(u / 2) = -u := by ring
    rwa [hneg] at hmul
  have hexp_mul : (1 - u / 2) ^ 2 * Real.exp u ≤ 1 := by
    calc (1 - u / 2) ^ 2 * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg u)
      _ = Real.exp (-u + u) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hpoly : 1 ≤ (1 - u / 2) ^ 2 * (1 + u + u ^ 2) := by
    have heq : (1 - u / 2) ^ 2 * (1 + u + u ^ 2) - 1 = u ^ 2 / 4 * (1 - 3 * u + u ^ 2) := by ring
    have hfac : 0 ≤ 1 - 3 * u + u ^ 2 := by nlinarith
    have hprod : 0 ≤ u ^ 2 / 4 * (1 - 3 * u + u ^ 2) := by positivity
    linarith
  have hsq_pos : 0 < (1 - u / 2) ^ 2 := sq_pos_of_pos hpos
  nlinarith

lemma capExcess_eq {k : ℕ} (hk : 1 ≤ k) :
    capExcess k = 2 * ((1 + 1 / (2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) - 1) := by
  unfold capExcess
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfac : (2 : ℝ) ^ k + 1 = (2 : ℝ) ^ k * (1 + 1 / (2 : ℝ) ^ k) := by
    field_simp
  rw [hfac, Real.mul_rpow (le_of_lt h2k) (by positivity)]
  have hroot : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rw [hroot]
  ring

lemma capExcess_pos {k : ℕ} (hk : 1 ≤ k) : 0 < capExcess k := by
  rw [capExcess_eq hk]
  have h0 : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
  have h1 : (1 : ℝ) < 1 + 1 / (2 : ℝ) ^ k := by linarith
  have h2 : (1 : ℝ) < (1 + 1 / (2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_lt_rpow h1 (by positivity)
  linarith

lemma capExcess_lt {k : ℕ} (hk : 2 ≤ k) :
    capExcess k < 2 * (1 / (2 : ℝ) ^ k) / (k : ℝ) := by
  rw [capExcess_eq (by omega)]
  set x : ℝ := 1 / (2 : ℝ) ^ k
  have hx : 0 < x := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbern := bernoulli_strict (div_pos hx hkpos) k hk
  have hsimp : (k : ℝ) * (x / (k : ℝ)) = x := mul_div_cancel₀ x (ne_of_gt hkpos)
  rw [hsimp] at hbern
  have hrpow := Real.rpow_lt_rpow (by linarith) hbern (by positivity : (0 : ℝ) < 1 / (k : ℝ))
  have hcancel : ((1 + x / (k : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = 1 + x / (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hkpos), Real.rpow_one]
  rw [hcancel] at hrpow
  have hmul : 2 * (x / (k : ℝ)) = 2 * x / (k : ℝ) := by ring
  linarith

lemma capExcess_ge {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 / (2 : ℝ) ^ k) / ((k : ℝ) + 1) ≤ capExcess k := by
  rw [capExcess_eq (by omega)]
  set x : ℝ := 1 / (2 : ℝ) ^ k
  have hx0 : 0 ≤ x := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h2k_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast this
  have hx_le : x ≤ 1 / 4 := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set u : ℝ := (k : ℝ) * (x / ((k : ℝ) + 1))
  have hu1 : u ≤ 1 / 4 := by
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk1pos]; linarith
    have : u = ((k : ℝ) / ((k : ℝ) + 1)) * x := by dsimp only [u]; ring
    rw [this]
    nlinarith
  have hsq_le : u ^ 2 ≤ x / ((k : ℝ) + 1) := by
    have hkd : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_le_two_pow k
    have h1 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ k := by nlinarith
    have h2 : u ^ 2 * ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 * x ^ 2 := by dsimp only [u]; field_simp
    have h3 : x * (2 : ℝ) ^ k = 1 := by dsimp only [x]; field_simp
    have h4 : (k : ℝ) ^ 2 * x ^ 2 ≤ x * ((k : ℝ) + 1) := by
      calc (k : ℝ) ^ 2 * x ^ 2 ≤ (((k : ℝ) + 1) * (2 : ℝ) ^ k) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
        _ = x * ((k : ℝ) + 1) * (x * (2 : ℝ) ^ k) := by ring
        _ = x * ((k : ℝ) + 1) := by rw [h3, mul_one]
    have h5 : u ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ (x / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ 2 := by
      rw [h2]
      have h6 : (x / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ 2 = x * ((k : ℝ) + 1) := by field_simp
      linarith
    exact le_of_mul_le_mul_right h5 (sq_pos_of_pos hk1pos)
  have hu_sum : 1 + u + u ^ 2 ≤ 1 + x := by
    have hdiff : u + x / ((k : ℝ) + 1) = x := by dsimp only [u]; field_simp
    linarith
  have hpow_le : (1 + x / ((k : ℝ) + 1)) ^ k ≤ 1 + x := by
    have h1 : 1 + x / ((k : ℝ) + 1) ≤ Real.exp (x / ((k : ℝ) + 1)) := by
      have := Real.add_one_le_exp (x / ((k : ℝ) + 1)); linarith
    have h2 : (1 + x / ((k : ℝ) + 1)) ^ k ≤ Real.exp (x / ((k : ℝ) + 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    rw [← Real.exp_nat_mul] at h2
    exact le_trans h2 (le_trans (exp_le_one_add_add_sq hu1) hu_sum)
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hcancel : ((1 + x / ((k : ℝ) + 1)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = 1 + x / ((k : ℝ) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hkpos), Real.rpow_one]
  rw [hcancel] at hrpow
  have hmul : 2 * (x / ((k : ℝ) + 1)) = 2 * x / ((k : ℝ) + 1) := by ring
  linarith

lemma capExcess_ratio_gt {d r : ℕ} (hd : 2 ≤ d) (hdr : d < r) :
    (2 : ℝ) ^ (r - d) < capExcess d / capExcess r := by
  have hr2 : 2 ≤ r := by omega
  have hr_pos : 0 < capExcess r := capExcess_pos (by omega)
  rw [lt_div_iff₀ hr_pos]
  have hlt := capExcess_lt hr2
  have hge := capExcess_ge hd
  have hden : ((d : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast (show d + 1 ≤ r by omega)
  have hstep : 2 * (1 / (2 : ℝ) ^ r) / (r : ℝ) ≤ 2 * (1 / (2 : ℝ) ^ r) / ((d : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hmul : (2 : ℝ) ^ (r - d) * capExcess r <
      (2 : ℝ) ^ (r - d) * (2 * (1 / (2 : ℝ) ^ r) / ((d : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hstep) (by positivity)
  have hpow : (2 : ℝ) ^ (r - d) * (2 : ℝ) ^ d = (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hdr)]
  have hsimp : (2 : ℝ) ^ (r - d) * (2 * (1 / (2 : ℝ) ^ r) / ((d : ℝ) + 1)) =
      2 * (1 / (2 : ℝ) ^ d) / ((d : ℝ) + 1) := by
    rw [← hpow]
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h2rd : (2 : ℝ) ^ (r - d) ≠ 0 := by positivity
    field_simp
  linarith

end ZhuProof

/-- **Corollary 2.5** (`cor:zhu-excess`), derived from Theorem 2.4 (`hZhu`). -/
theorem cor_zhu_excess_of (hZhu : stmt_thm_zhu_main) : stmt_cor_zhu_excess := by
  refine ⟨fun d r hd hdr => ZhuProof.capExcess_ratio_gt hd hdr, fun n hn => ?_, fun n hn => ?_⟩
  · have hn2 : 2 ≤ n := by omega
    have hcap := (hZhu.1 n (by omega)).2.2.1
    have hlt_pair := hZhu.2.1.2.2 n hn
    have hdr : redD n < zhuR n := lt_of_le_of_lt hlt_pair.1 hlt_pair.2
    have hd2 : 2 ≤ redD n := ZhuProof.two_le_redD hn2
    have hratio := ZhuProof.capExcess_ratio_gt hd2 hdr
    have hnum : capExcess (redD n) ≤ shannonCap (oddCycleComp n) - 2 := by
      unfold capExcess; linarith
    have hrpos : 0 < capExcess (zhuR n) := ZhuProof.capExcess_pos (by omega)
    exact lt_of_lt_of_le hratio (div_le_div_of_nonneg_right hnum (le_of_lt hrpos))
  · have hn_or : n = 7 ∨ 9 ≤ n := Or.inr (by omega)
    have hcap := (hZhu.1 n (by omega)).2.2.1
    have hlt_pair := hZhu.2.1.2.2 n hn_or
    have hdr : redD n < zhuR n := lt_of_le_of_lt hlt_pair.1 hlt_pair.2
    have hd2 : 2 ≤ redD n := ZhuProof.two_le_redD (by omega)
    have hratio := ZhuProof.capExcess_ratio_gt hd2 hdr
    have hnum : capExcess (redD n) ≤ shannonCap (oddCycleComp n) - 2 := by
      unfold capExcess; linarith
    have hrpos : 0 < capExcess (zhuR n) := ZhuProof.capExcess_pos (by omega)
    have hpart2 : (2 : ℝ) ^ (zhuR n - redD n) <
        (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n) :=
      lt_of_lt_of_le hratio (div_le_div_of_nonneg_right hnum (le_of_lt hrpos))
    have hpart3 := hZhu.2.2.1 n hn
    have hred_r : (redD n : ℝ) ≤ (gRec2 n 1 : ℝ) := by exact_mod_cast hpart3.1
    have hsub_r : ((zhuR n - redD n : ℕ) : ℝ) = (zhuR n : ℝ) - (redD n : ℝ) :=
      Nat.cast_sub (le_of_lt hdr)
    have hexp_le : (zhuR n : ℝ) / 170 ≤ ((zhuR n - redD n : ℕ) : ℝ) := by
      have hr0 : (0 : ℝ) ≤ (zhuR n : ℝ) := Nat.cast_nonneg _
      linarith [hpart3.2]
    have hpow_le : (2 : ℝ) ^ ((zhuR n : ℝ) / 170) ≤ (2 : ℝ) ^ (zhuR n - redD n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    exact lt_of_le_of_lt hpow_le hpart2

end GoodBox
