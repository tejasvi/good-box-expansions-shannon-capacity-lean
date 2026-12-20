import GoodBox.TMLex

/-!
# Section 6: Thue–Morse integer recurrence and `λ_k ↑ τ_TM`

Establishes the analytic part of **Theorem 6.2**:
* `tmVal_succ`: `tmVal (k + 1) = (tmVal k + 1) * (2 ^ (2 ^ k) - 1)`, and `tmVal_le`;
* `tm_lam_step`: exact positive increment `λ_{k+1} - λ_k > 0`;
* `tm_lam_tendsto` and `tmConst_pos`: `λ_k → tmConst` and `0 < tmConst`.
-/

namespace GoodBox

open Filter Topology

namespace TMProof

theorem sum_pow_two_range (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    omega

theorem tmVal_zero : tmVal 0 = 0 := by decide

theorem tmVal_le (k : ℕ) : tmVal k ≤ 2 ^ (2 ^ k - 1) - 1 := by
  unfold tmVal
  set d : ℕ := 2 ^ k
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have h0 : ∑ n ∈ Finset.range d, (if tmBit n then 2 ^ (d - 1 - n) else 0) =
      ∑ n ∈ Finset.range (d - 1), (if tmBit (n + 1) then 2 ^ (d - 1 - (n + 1)) else 0) := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd_eq, Finset.sum_range_succ']
    simp only [Nat.sub_add_cancel hd, tmBit_zero, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [h0]
  calc ∑ n ∈ Finset.range (d - 1), (if tmBit (n + 1) then 2 ^ (d - 1 - (n + 1)) else 0)
      ≤ ∑ n ∈ Finset.range (d - 1), 2 ^ (d - 1 - 1 - n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · have heq : d - 1 - (n + 1) = d - 1 - 1 - n := by omega
          rw [heq]
        · exact Nat.zero_le _
    _ = ∑ n ∈ Finset.range (d - 1), 2 ^ n :=
        Finset.sum_range_reflect (fun i => 2 ^ i) (d - 1)
    _ = 2 ^ (d - 1) - 1 := sum_pow_two_range (d - 1)

theorem tmVal_lt_two_pow (k : ℕ) : tmVal k < 2 ^ (2 ^ k) := by
  have h1 := tmVal_le k
  have h2 : 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h3 : 1 ≤ 2 ^ (2 ^ k - 1) := Nat.one_le_two_pow
  omega

theorem two_mul_tmVal_add_one_lt (k : ℕ) : 2 * tmVal k + 1 < 2 ^ (2 ^ k) := by
  have h1 := tmVal_le k
  have hpow : 2 * 2 ^ (2 ^ k - 1) = 2 ^ (2 ^ k) := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
  have hpos : 1 ≤ 2 ^ (2 ^ k - 1) := Nat.one_le_two_pow
  omega

theorem tmVal_succ (k : ℕ) : tmVal (k + 1) = (tmVal k + 1) * (2 ^ (2 ^ k) - 1) := by
  set d : ℕ := 2 ^ k
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = d + d := by dsimp only [d]; rw [pow_succ']; omega
  conv_lhs => unfold tmVal; rw [hpow, Finset.sum_range_add]
  have hfirst : (∑ n ∈ Finset.range d, if tmBit n then 2 ^ (d + d - 1 - n) else 0) =
      tmVal k * 2 ^ d := by
    unfold tmVal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnd : n < d := Finset.mem_range.1 hn
    split_ifs
    · have heq : d + d - 1 - n = (d - 1 - n) + d := by omega
      rw [heq, pow_add]
    · simp
  have hsecond : (∑ n ∈ Finset.range d, if tmBit (d + n) then 2 ^ (d + d - 1 - (d + n)) else 0) +
      tmVal k = 2 ^ d - 1 := by
    unfold tmVal
    rw [← Finset.sum_add_distrib]
    have hsum : (∑ n ∈ Finset.range d,
        ((if tmBit (d + n) then 2 ^ (d + d - 1 - (d + n)) else 0) +
          (if tmBit n then 2 ^ (d - 1 - n) else 0))) =
        ∑ n ∈ Finset.range d, 2 ^ (d - 1 - n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnd : n < d := Finset.mem_range.1 hn
      have hbit : tmBit (d + n) = !(tmBit n) := by rw [add_comm]; exact tmBit_add_pow k n hnd
      have hexp : d + d - 1 - (d + n) = d - 1 - n := by omega
      rw [hbit, hexp]
      cases tmBit n <;> simp
    rw [hsum, Finset.sum_range_reflect (fun i => 2 ^ i) d, sum_pow_two_range]
  have hle : tmVal k ≤ 2 ^ d - 1 := Nat.le_sub_one_of_lt (tmVal_lt_two_pow k)
  have hsec_eq : (∑ n ∈ Finset.range d, if tmBit (d + n) then 2 ^ (d + d - 1 - (d + n)) else 0) =
      2 ^ d - 1 - tmVal k := by omega
  rw [hfirst, hsec_eq]
  have hmul : (tmVal k + 1) * (2 ^ d - 1) + tmVal k = tmVal k * 2 ^ d + (2 ^ d - 1) := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    zify [h2d]
    ring
  omega

theorem tm_lam_step (k : ℕ) :
    let lam : ℕ → ℝ := fun k => ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)
    lam (k + 1) - lam k =
      ((2 ^ (2 ^ k) : ℝ) - 2 * (tmVal k : ℝ) - 1) /
        (((2 ^ (2 ^ (k + 1)) + 1 : ℕ) : ℝ) * ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)) ∧
    0 < lam (k + 1) - lam k := by
  intro lam
  set d : ℕ := 2 ^ k
  have hden1 : (0 : ℝ) < ((2 ^ (2 ^ (k + 1)) + 1 : ℕ) : ℝ) := by positivity
  have hden0 : (0 : ℝ) < ((2 ^ d + 1 : ℕ) : ℝ) := by positivity
  have hstep : lam (k + 1) - lam k =
      ((2 ^ d : ℝ) - 2 * (tmVal k : ℝ) - 1) /
        (((2 ^ (2 ^ (k + 1)) + 1 : ℕ) : ℝ) * ((2 ^ d + 1 : ℕ) : ℝ)) := by
    dsimp only [lam]
    rw [div_sub_div _ _ hden1.ne' hden0.ne']
    congr 1
    have hT : ((tmVal (k + 1) : ℕ) : ℝ) = ((tmVal k : ℝ) + 1) * ((2 : ℝ) ^ d - 1) := by
      rw [tmVal_succ]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
    have hpow2 : ((2 ^ (2 ^ (k + 1)) : ℕ) : ℝ) = ((2 : ℝ) ^ d) ^ 2 := by
      have heq : 2 ^ (k + 1) = d * 2 := by dsimp only [d]; rw [pow_succ]
      rw [heq, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    push_cast [hT, hpow2]
    ring
  refine ⟨hstep, ?_⟩
  rw [hstep]
  refine div_pos ?_ (mul_pos hden1 hden0)
  have hnum : (2 * tmVal k + 1 : ℝ) < (2 ^ d : ℝ) := by
    exact_mod_cast two_mul_tmVal_add_one_lt k
  linarith

theorem summable_inv_two_pow_succ : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ (i + 1) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact (summable_nat_add_iff 1).2 h

theorem tsum_inv_two_pow_succ : (∑' i : ℕ, ((2 : ℝ)⁻¹) ^ (i + 1)) = 1 := by
  have h : (fun i : ℕ => ((2 : ℝ)⁻¹) ^ (i + 1)) = fun i => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
    ext i; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tm_lam_tendsto :
    Tendsto (fun k => ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)) atTop (𝓝 tmConst) := by
  have hsum_tm : Summable fun n : ℕ => if tmBit n then ((2 : ℝ)⁻¹) ^ (n + 1) else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow_succ
  have hdist : ∀ k : ℕ,
      |((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ) - tmConst| ≤
        2 * ((2 : ℝ)⁻¹) ^ (2 ^ k) := by
    intro k
    set d : ℕ := 2 ^ k
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hsplit : tmConst = (∑ n ∈ Finset.range d, if tmBit n then ((2 : ℝ)⁻¹) ^ (n + 1) else 0) +
        ∑' m : ℕ, if tmBit (m + d) then ((2 : ℝ)⁻¹) ^ (m + d + 1) else 0 :=
      (hsum_tm.sum_add_tsum_nat_add d).symm
    have hpart : (∑ n ∈ Finset.range d, if tmBit n then ((2 : ℝ)⁻¹) ^ (n + 1) else 0) =
        (tmVal k : ℝ) / (2 : ℝ) ^ d := by
      rw [eq_div_iff h2d_pos.ne', Finset.sum_mul]
      unfold tmVal
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnd : n < d := Finset.mem_range.1 hn
      split_ifs
      · rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, inv_mul_eq_div, div_eq_iff (by positivity)]
        rw [← pow_add, show d - 1 - n + (n + 1) = d by omega]
      · simp
    have htail_ge : 0 ≤ ∑' m : ℕ, if tmBit (m + d) then ((2 : ℝ)⁻¹) ^ (m + d + 1) else 0 :=
      tsum_nonneg fun _ => by split_ifs <;> positivity
    have htail_le : (∑' m : ℕ, if tmBit (m + d) then ((2 : ℝ)⁻¹) ^ (m + d + 1) else 0) ≤
        ((2 : ℝ)⁻¹) ^ d := by
      have hdom : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ (m + d + 1)) = ((2 : ℝ)⁻¹) ^ d := by
        have hfn : (fun m : ℕ => ((2 : ℝ)⁻¹) ^ (m + d + 1)) =
            fun m => ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ)⁻¹) ^ (m + 1) := by
          ext m; rw [← pow_add, show d + (m + 1) = m + d + 1 by omega]
        rw [hfn, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
      rw [← hdom]
      exact ((summable_nat_add_iff d).2 hsum_tm).tsum_le_tsum
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        ((summable_nat_add_iff d).2 summable_inv_two_pow_succ)
    have htm_lo : (tmVal k : ℝ) / (2 : ℝ) ^ d ≤ tmConst := by linarith
    have htm_hi : tmConst ≤ ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d := by
      rw [hsplit, hpart, add_div, one_div]; rw [inv_pow] at htail_le; linarith
    have hlam_diff : |((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) -
        ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d| ≤ ((2 : ℝ)⁻¹) ^ d := by
      have hden : (0 : ℝ) < (2 : ℝ) ^ d + 1 := by positivity
      have heq : ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) -
          ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d =
          -((tmVal k : ℝ) + 1) / (((2 : ℝ) ^ d + 1) * (2 : ℝ) ^ d) := by
        push_cast; field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (tmVal k : ℝ) + 1),
        abs_of_pos (mul_pos hden h2d_pos), inv_pow, div_le_iff₀ (mul_pos hden h2d_pos),
        mul_comm ((2 : ℝ) ^ d + 1), ← mul_assoc, inv_mul_cancel₀ h2d_pos.ne', one_mul]
      have hle : (tmVal k : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (tmVal_lt_two_pow k).le
      linarith
    have htm_diff : |((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d - tmConst| ≤ ((2 : ℝ)⁻¹) ^ d := by
      rw [abs_le, inv_pow]
      have hinv_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ := by positivity
      constructor
      · linarith
      · have hsub : ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d - (tmVal k : ℝ) / (2 : ℝ) ^ d =
            ((2 : ℝ) ^ d)⁻¹ := by field_simp; ring
        linarith
    calc |((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) - tmConst|
        = |(((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) - ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d) +
            (((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d - tmConst)| := by ring_nf
      _ ≤ |((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ) - ((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d| +
            |((tmVal k : ℝ) + 1) / (2 : ℝ) ^ d - tmConst| := abs_add_le _ _
      _ ≤ ((2 : ℝ)⁻¹) ^ d + ((2 : ℝ)⁻¹) ^ d := add_le_add hlam_diff htm_diff
      _ = 2 * ((2 : ℝ)⁻¹) ^ d := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_lim : Tendsto (fun k : ℕ => 2 * ((2 : ℝ)⁻¹) ^ (2 ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le) tendsto_id
    simpa only [Function.comp_def, mul_zero] using (h1.comp h2).const_mul (2 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow_lim.eventually (gt_mem_nhds hε))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hdist k) (hN k hk)

theorem tmConst_pos : 0 < tmConst := by
  have hmono : StrictMono (fun k => ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)) :=
    strictMono_nat_of_lt_succ fun k => sub_pos.1 (tm_lam_step k).2
  have h0 : (0 : ℝ) < ((tmVal 0 + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ 0) + 1 : ℕ) : ℝ) := by positivity
  exact lt_of_lt_of_le h0
    (ge_of_tendsto tm_lam_tendsto (Eventually.of_forall fun k => hmono.monotone (Nat.zero_le k)))

end TMProof

end GoodBox
