import GoodBox.Spec3
import GoodBox.KaryLink
import GoodBox.ZhuExcess
import GoodBox.ZhuReg

/-!
# Section 2 (Theorem 2.4(4) concrete bounds & Corollary 2.5 for `n ≥ 3000`)

Proves `GoodBox.thm_zhu_concrete : GoodBox.stmt_thm_zhu_concrete`:
1. Exact evaluation `redD 7 = 18`;
2. `(gRec2 n 1 : ℝ) < (9 / 10) * (zhuR n : ℝ)` for all `n ≥ 121` (via five threshold sweeps on
   `[121, 259]` and a kernel-verified Abel-summation certificate at `M = 260`);
3. `(redD n : ℝ) ≤ (9374870000731 / 10610272491227) * (zhuR n : ℝ) < (8836 / 10000) * (zhuR n : ℝ)`
   for all `n ≥ 3000` (via a kernel-verified Abel-summation certificate at `M = 3000`);
4. `(2 : ℝ) ^ ((116 / 1000) * (zhuR n : ℝ)) < (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n)`
   for all `n ≥ 3000`.
-/

namespace GoodBox

namespace ZhuCertProof

open ZhuProof

/-! ### Part 1: Exact value `redD 7 = 18` -/

lemma gRec7_six : gRec 7 6 = 2 := by
  rw [gRec_of_lt (by omega) (by omega : 6 < 7)]
  have h1 : gRec 7 (6 + 1) + gRec 7 (2 * 6) = 2 := by
    rw [show 6 + 1 = 7 by omega, show 2 * 6 = 12 by omega,
      gRec_of_ge le_rfl, gRec_of_ge (by omega : 7 ≤ 12)]
  rw [h1]
  refine min_eq_left (Finset.le_inf' _ _ fun x _ => ?_)
  have hpos1 := gRec_pos 7 (6 + x.1)
  have hpos2 := gRec_pos 7 (cTop 6 x.1)
  omega

lemma gRec7_five : gRec 7 5 = 3 := by
  rw [gRec_of_lt (by omega) (by omega : 5 < 7)]
  have h1 : gRec 7 (5 + 1) + gRec 7 (2 * 5) = 3 := by
    rw [show 5 + 1 = 6 by omega, show 2 * 5 = 10 by omega,
      gRec7_six, gRec_of_ge (by omega : 7 ≤ 10)]
  rw [h1]
  refine min_eq_left (Finset.le_inf' _ _ fun x _ => ?_)
  have ht2 : 2 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
  have hsum : x.1 ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 5 + 2 * j + 1) := by
    calc x.1 = ∑ _j ∈ Finset.range x.1, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 5 + 2 * j + 1) :=
        Finset.sum_le_sum fun j _ => gRec_pos 7 _
  have hpos1 := gRec_pos 7 (5 + x.1)
  have hpos2 := gRec_pos 7 (cTop 5 x.1)
  omega

lemma gRec7_four : gRec 7 4 = 4 := by
  rw [gRec_of_lt (by omega) (by omega : 4 < 7)]
  have h1 : gRec 7 (4 + 1) + gRec 7 (2 * 4) = 4 := by
    rw [show 4 + 1 = 5 by omega, show 2 * 4 = 8 by omega,
      gRec7_five, gRec_of_ge (by omega : 7 ≤ 8)]
  rw [h1]
  refine min_eq_left (Finset.le_inf' _ _ fun x _ => ?_)
  have ht2 : 2 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
  have hsum : x.1 ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 4 + 2 * j + 1) := by
    calc x.1 = ∑ _j ∈ Finset.range x.1, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 4 + 2 * j + 1) :=
        Finset.sum_le_sum fun j _ => gRec_pos 7 _
  have hpos1 := gRec_pos 7 (4 + x.1)
  have hpos2 := gRec_pos 7 (cTop 4 x.1)
  omega

lemma gRec7_three : gRec 7 3 = 6 := by
  rw [gRec_of_lt (by omega) (by omega : 3 < 7)]
  have h1 : gRec 7 (3 + 1) + gRec 7 (2 * 3) = 6 := by
    rw [show 3 + 1 = 4 by omega, show 2 * 3 = 6 by omega, gRec7_four, gRec7_six]
  rw [h1]
  refine min_eq_left (Finset.le_inf' _ _ fun x _ => ?_)
  have hmem := Finset.mem_Icc.mp x.2
  have hsum : x.1 ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 3 + 2 * j + 1) := by
    calc x.1 = ∑ _j ∈ Finset.range x.1, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 3 + 2 * j + 1) :=
        Finset.sum_le_sum fun j _ => gRec_pos 7 _
  have hpos2 := gRec_pos 7 (cTop 3 x.1)
  have ht4 : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by omega
  rcases ht4 with h | h | h
  · rw [h] at hsum hpos2 ⊢; rw [show 3 + 2 = 5 by omega, gRec7_five]; omega
  · rw [h] at hsum hpos2 ⊢; rw [show 3 + 3 = 6 by omega, gRec7_six]; omega
  · rw [h] at hsum hpos2 ⊢; have hpos1 := gRec_pos 7 (3 + 4); omega

lemma gRec7_two : gRec 7 2 = 9 := by
  have hle : gRec 7 2 ≤ 9 := by
    have h2 := gRec_le_gRec2 7 2
    have hstep := gRec2_le_step2 (n := 7) (a := 2) (by omega) (by omega)
    have a1 := gRec2_le_zhuF 7 4
    have a2 := gRec2_le_zhuF 7 5
    have a3 := gRec2_le_zhuF 7 7
    have f4 : zhuF 7 4 = 4 := zhuF_upper_half (by omega) (by omega) (by omega)
    have f5 : zhuF 7 5 = 3 := zhuF_upper_half (by omega) (by omega) (by omega)
    have f7 : zhuF 7 7 = 1 := zhuF_of_ge le_rfl
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at hstep
    omega
  have hge : 9 ≤ gRec 7 2 := by
    rw [gRec_of_lt (by omega) (by omega : 2 < 7)]
    refine le_min ?_ (Finset.le_inf' _ _ fun x _ => ?_)
    · rw [show 2 + 1 = 3 by omega, show 2 * 2 = 4 by omega, gRec7_three, gRec7_four]; omega
    · have hmem := Finset.mem_Icc.mp x.2
      have hsum : x.1 + 2 ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 2 + 2 * j + 1) := by
        have h0 : 0 ∈ Finset.range x.1 := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0, show 2 * 2 + 2 * 0 + 1 = 5 by omega, gRec7_five]
        have hrest : x.1 - 1 ≤ ∑ j ∈ (Finset.range x.1).erase 0, gRec 7 (2 * 2 + 2 * j + 1) := by
          calc x.1 - 1 = ((Finset.range x.1).erase 0).card := by simp [h0]
            _ = ∑ _j ∈ (Finset.range x.1).erase 0, 1 := by simp
            _ ≤ ∑ j ∈ (Finset.range x.1).erase 0, gRec 7 (2 * 2 + 2 * j + 1) :=
              Finset.sum_le_sum fun j _ => gRec_pos 7 _
        omega
      have ht5 : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
      rcases ht5 with h | h | h | h
      · rw [h] at hsum ⊢
        rw [show 2 + 2 = 4 by omega, gRec7_four]
        have hpos := gRec_pos 7 (cTop 2 2); omega
      · rw [h] at hsum ⊢
        rw [show 2 + 3 = 5 by omega, show cTop 2 3 = 5 by rfl, gRec7_five]; omega
      · rw [h] at hsum ⊢
        rw [show 2 + 4 = 6 by omega, show cTop 2 4 = 5 by rfl, gRec7_six, gRec7_five]; omega
      · rw [h] at hsum ⊢
        rw [show cTop 2 5 = 4 by rfl, gRec7_four]
        have hpos := gRec_pos 7 (2 + 5); omega
  omega

lemma redD_seven_eq : redD 7 = 18 := by
  have hle : redD 7 ≤ 18 := thm_zhu_part2.1
  have hge : 18 ≤ redD 7 := by
    unfold redD
    rw [gRec_of_lt le_rfl (by omega : 1 < 7)]
    refine le_min ?_ (Finset.le_inf' _ _ fun x _ => ?_)
    · rw [show 1 + 1 = 2 by omega, show 2 * 1 = 2 by omega, gRec7_two]
    · have hmem := Finset.mem_Icc.mp x.2
      have hsum : 9 ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 1 + 2 * j + 1) := by
        have hsub : Finset.range 2 ⊆ Finset.range x.1 := Finset.range_mono hmem.1
        calc 9 = gRec 7 (2 * 1 + 2 * 0 + 1) + gRec 7 (2 * 1 + 2 * 1 + 1) := by
              rw [show 2 * 1 + 2 * 0 + 1 = 3 by omega, show 2 * 1 + 2 * 1 + 1 = 5 by omega,
                gRec7_three, gRec7_five]
          _ = ∑ j ∈ Finset.range 2, gRec 7 (2 * 1 + 2 * j + 1) := by
              rw [Finset.sum_range_succ, Finset.sum_range_one]
          _ ≤ ∑ j ∈ Finset.range x.1, gRec 7 (2 * 1 + 2 * j + 1) :=
              Finset.sum_le_sum_of_subset hsub
      have ht6 : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 ∨ x.1 = 6 := by omega
      rcases ht6 with h | h | h | h | h
      · rw [h] at hsum ⊢
        rw [show 1 + 2 = 3 by omega, show cTop 1 2 = 3 by rfl, gRec7_three]; omega
      · rw [h] at hsum ⊢
        rw [show 1 + 3 = 4 by omega, show cTop 1 3 = 2 by rfl, gRec7_four, gRec7_two]; omega
      · rw [h] at hsum ⊢
        rw [show 1 + 4 = 5 by omega, show cTop 1 4 = 2 by rfl, gRec7_five, gRec7_two]; omega
      · rw [h] at hsum ⊢
        rw [show 1 + 5 = 6 by omega, show cTop 1 5 = 2 by rfl, gRec7_six, gRec7_two]; omega
      · rw [h] at hsum ⊢
        rw [show cTop 1 6 = 2 by rfl, gRec7_two]
        have hpos := gRec_pos 7 (1 + 6); omega
  omega

/-! ### Part 2: Kernel-verified sweep and Abel-summation certificates -/

abbrev B26 : ℕ := 2 ^ 26
abbrev B52 : ℕ := 2 ^ 52

def sweepRun (cut lo p q r : ℕ) : Bool :=
  let f := regStep B26 (B26 * B26 * B26) cut lo true
  (runR1 f r (runR2 f p q (initReg B26))).ok

lemma sweepRun_sound {cut lo p q r : ℕ} (hlo : 1 ≤ lo) (hhi : 1 ≤ p * q + r)
    (hchk : sweepRun cut lo p q r = true) :
    ∀ n, lo ≤ n → n ≤ p * q + r → 10 * gRec2 n 1 < 9 * zhuR n := by
  dsimp only [sweepRun] at hchk
  rw [runR1_eq, runR2_eq, ← Function.iterate_add_apply, add_comm] at hchk
  exact sweep_cert_sound (B := B26) (by norm_num) hlo hhi hchk

lemma cert_sweep_121_124 : sweepRun 59 121 12 10 4 = true := rfl
lemma cert_sweep_125_131 : sweepRun 61 125 13 10 1 = true := rfl
lemma cert_sweep_132_145 : sweepRun 65 132 14 10 5 = true := rfl
lemma cert_sweep_146_199 : sweepRun 75 146 19 10 9 = true := rfl
lemma cert_sweep_200_259 : sweepRun 81 200 25 10 9 = true := rfl

def certAbel260 : Bool :=
  let f := regStep B26 (B26 * B26 * B26) 87 0 false
  let built := runR2 f 37 7 (initReg B26)
  let p := prefStep B26 8995 10000
  let pref := runP2 p 37 7 ⟨built.sA, built.sB, 0, 0, true⟩
  built.ok && Nat.ble built.totA (B26 - 1) && Nat.ble built.totB (B26 - 1) && pref.ok

lemma cert_abel_260 : certAbel260 = true := rfl

def certAbel3000 : Bool :=
  let f := regStep B52 (B52 * B52 * B52) 750 0 false
  let b1 := runR3 f 15 15 13 (initReg B52)
  let b2 := runR2 f 10 7 b1
  let built := runR1 f 4 b2
  let p := prefStep B52 9374870000731 10610272491227
  let p1 := runP3 p 15 15 13 ⟨built.sA, built.sB, 0, 0, true⟩
  let p2 := runP2 p 10 7 p1
  let pref := runP1 p 4 p2
  built.ok && Nat.ble built.totA (B52 - 1) && Nat.ble built.totB (B52 - 1) && pref.ok

lemma cert_abel_3000 : certAbel3000 = true := rfl

lemma run_decomp_3000 (f : RegState → RegState) (st : RegState) :
    runR1 f 4 (runR2 f 10 7 (runR3 f 15 15 13 st)) = f^[2999] st := by
  rw [runR1_eq, runR2_eq, runR3_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

lemma pref_decomp_3000 (p : PrefState → PrefState) (st : PrefState) :
    runP1 p 4 (runP2 p 10 7 (runP3 p 15 15 13 st)) = p^[2999] st := by
  rw [runP1_eq, runP2_eq, runP3_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

lemma gRec2_lt_nine_tenths_of_ge_121 {n : ℕ} (hn : 121 ≤ n) :
    (gRec2 n 1 : ℝ) < (9 : ℝ) / 10 * (zhuR n : ℝ) := by
  by_cases h260 : 260 ≤ n
  · have hchk := cert_abel_260
    unfold certAbel260 at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hok, hfitA⟩, hfitB⟩, hpref⟩
    have hbuilt : runR2 (regStep B26 (B26 * B26 * B26) 87 0 false) 37 7 (initReg B26) =
        (regStep B26 (B26 * B26 * B26) 87 0 false)^[259] (initReg B26) :=
      runR2_eq _ 37 7 _
    rw [hbuilt] at hok hfitA hfitB hpref
    rw [runP2_eq] at hpref
    have hB1 : 1 ≤ B26 := by norm_num
    have hA_lt : ((regStep B26 (B26 * B26 * B26) 87 0 false)^[259] (initReg B26)).totA < B26 := by
      have := Nat.le_of_ble_eq_true hfitA; omega
    have hB_lt : ((regStep B26 (B26 * B26 * B26) 87 0 false)^[259] (initReg B26)).totB < B26 := by
      have := Nat.le_of_ble_eq_true hfitB; omega
    have hbound := abel_cert_sound (B := B26) (M := 260) (cut := 87) (Kmax := 518)
      (num := 8995) (den := 10000) (by norm_num) (by omega) (by omega) (by omega)
      (by omega) (by omega) hok hA_lt hB_lt hpref n h260
    have hrpos : (0 : ℝ) < (zhuR n : ℝ) := Nat.cast_pos.mpr (zhuF_pos n 1)
    linarith
  · have hnat : 10 * gRec2 n 1 < 9 * zhuR n := by
      by_cases h1 : n ≤ 124
      · exact sweepRun_sound (by omega) (by omega) cert_sweep_121_124 n hn h1
      · by_cases h2 : n ≤ 131
        · exact sweepRun_sound (by omega) (by omega) cert_sweep_125_131 n (by omega) h2
        · by_cases h3 : n ≤ 145
          · exact sweepRun_sound (by omega) (by omega) cert_sweep_132_145 n (by omega) h3
          · by_cases h4 : n ≤ 199
            · exact sweepRun_sound (by omega) (by omega) cert_sweep_146_199 n (by omega) h4
            · exact sweepRun_sound (by omega) (by omega) cert_sweep_200_259 n (by omega) (by omega)
    have hreal : (10 : ℝ) * (gRec2 n 1 : ℝ) < (9 : ℝ) * (zhuR n : ℝ) := by exact_mod_cast hnat
    linarith

lemma redD_le_cert_3000 {n : ℕ} (hn : 3000 ≤ n) :
    (redD n : ℝ) ≤ (9374870000731 : ℝ) / 10610272491227 * (zhuR n : ℝ) ∧
    (redD n : ℝ) < (8836 : ℝ) / 10000 * (zhuR n : ℝ) := by
  have hchk := cert_abel_3000
  unfold certAbel3000 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hok, hfitA⟩, hfitB⟩, hpref⟩
  have hbuilt :
      runR1 (regStep B52 (B52 * B52 * B52) 750 0 false) 4
        (runR2 (regStep B52 (B52 * B52 * B52) 750 0 false) 10 7
          (runR3 (regStep B52 (B52 * B52 * B52) 750 0 false) 15 15 13 (initReg B52))) =
      (regStep B52 (B52 * B52 * B52) 750 0 false)^[2999] (initReg B52) :=
    run_decomp_3000 _ _
  rw [hbuilt] at hok hfitA hfitB hpref
  rw [pref_decomp_3000] at hpref
  have hB1 : 1 ≤ B52 := by norm_num
  have hA_lt : ((regStep B52 (B52 * B52 * B52) 750 0 false)^[2999] (initReg B52)).totA < B52 := by
    have := Nat.le_of_ble_eq_true hfitA; omega
  have hB_lt : ((regStep B52 (B52 * B52 * B52) 750 0 false)^[2999] (initReg B52)).totB < B52 := by
    have := Nat.le_of_ble_eq_true hfitB; omega
  have hbound := abel_cert_sound (B := B52) (M := 3000) (cut := 750) (Kmax := 5998)
    (num := 9374870000731) (den := 10610272491227) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) hok hA_lt hB_lt hpref n hn
  have hred : (redD n : ℝ) ≤ (gRec2 n 1 : ℝ) := by exact_mod_cast redD_le_gRec2 n
  have hrpos : (0 : ℝ) < (zhuR n : ℝ) := Nat.cast_pos.mpr (zhuF_pos n 1)
  have hmain : (redD n : ℝ) ≤ (9374870000731 : ℝ) / 10610272491227 * (zhuR n : ℝ) :=
    le_trans hred hbound
  refine ⟨hmain, ?_⟩
  have hlt : (9374870000731 : ℝ) / 10610272491227 < (8836 : ℝ) / 10000 := by norm_num
  have hmul := mul_lt_mul_of_pos_right hlt hrpos
  linarith

lemma excess_ge_3000 {n : ℕ} (hn : 3000 ≤ n) :
    (2 : ℝ) ^ ((116 : ℝ) / 1000 * (zhuR n : ℝ)) <
      (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n) := by
  have hZhu : stmt_thm_zhu_main := thm_zhu_main_of lem_kary_link lem_kary_down
  have hCor : stmt_cor_zhu_excess := cor_zhu_excess_of hZhu
  have hpart2 := hCor.2.1 n (Or.inr (by omega))
  have hbound := (redD_le_cert_3000 hn).2
  have hlt_pair := hZhu.2.1.2.2 n (Or.inr (by omega))
  have hdr : redD n < zhuR n := lt_of_le_of_lt hlt_pair.1 hlt_pair.2
  have hsub : ((zhuR n - redD n : ℕ) : ℝ) = (zhuR n : ℝ) - (redD n : ℝ) :=
    Nat.cast_sub (le_of_lt hdr)
  have hexp : (116 : ℝ) / 1000 * (zhuR n : ℝ) ≤ ((zhuR n - redD n : ℕ) : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (zhuR n : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow : (2 : ℝ) ^ ((116 : ℝ) / 1000 * (zhuR n : ℝ)) ≤ (2 : ℝ) ^ (zhuR n - redD n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  exact lt_of_le_of_lt hpow hpart2

end ZhuCertProof

/-- **Theorem 2.4(4) concrete rational bounds & Corollary 2.5 (`n ≥ 3000`)**, together with exact
`redD 7 = 18`. -/
theorem thm_zhu_concrete : stmt_thm_zhu_concrete :=
  ⟨ZhuCertProof.redD_seven_eq,
   fun _n hn => ZhuCertProof.gRec2_lt_nine_tenths_of_ge_121 hn,
   fun _n hn => ZhuCertProof.redD_le_cert_3000 hn,
   fun _n hn => ZhuCertProof.excess_ge_3000 hn⟩

end GoodBox
