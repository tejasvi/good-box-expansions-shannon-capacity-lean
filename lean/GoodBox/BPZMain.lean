import GoodBox.BPZCrit
import GoodBox.BPZInv
import GoodBox.BPZMinors

/-!
# Section 5, Theorem 5.2 and Corollary 5.3: 5-parameter BPZ perturbations

Combines `BPZCrit`, `BPZInv`, and `BPZMinors` to prove Theorem 5.2 (`GoodBox.thm_bpz_pert`) and
Corollary 5.3 (`GoodBox.cor_bpz_conj`), resolving both Buys–Polak–Zuiddam `P_0`-matrix
perturbation conjectures for all `d ≥ 3` and `l ≥ 1`.
-/

namespace GoodBox

namespace BPZProof

section Part3Helpers

variable {d b k t r : ℕ}

private theorem bpz_b_mul_D (hd : 3 ≤ d) :
    (b : ℤ) * bpzD d b k t = bpzA d b k t r - (r : ℤ) := by
  unfold bpzD bpzA
  have h1 : (b : ℤ) ^ d = (b : ℤ) * (b : ℤ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have h2 : (b : ℤ) ^ (d - 1) = (b : ℤ) * (b : ℤ) ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    ring
  rw [h1, h2]
  ring

private theorem bpz_a_mul_pdiv (hd : 3 ≤ d) :
    bpzA d b k t r * bpzPdivA d b k t r = bpzP d b k t r := by
  unfold bpzPdivA bpzP
  have h : (bpzA d b k t r) ^ (d - 2) = bpzA d b k t r * (bpzA d b k t r) ^ (d - 3) := by
    conv_lhs => rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
    ring
  rw [h]
  ring

private theorem bpz_b_mul_pdiv (hd : 3 ≤ d) :
    (b : ℤ) * bpzPdivA d b k t r = bpzQ d b k t r := by
  unfold bpzPdivA bpzQ
  have h := bpz_b_mul_D (r := r) (k := k) (t := t) (b := b) hd
  calc (b : ℤ) * (bpzA d b k t r ^ (d - 3) * ((k : ℤ) * bpzA d b k t r + (t : ℤ) * bpzD d b k t))
      = bpzA d b k t r ^ (d - 3) *
          ((k : ℤ) * (b : ℤ) * bpzA d b k t r + (t : ℤ) * ((b : ℤ) * bpzD d b k t)) := by ring
    _ = bpzA d b k t r ^ (d - 3) *
          ((k : ℤ) * (b : ℤ) * bpzA d b k t r + (t : ℤ) * (bpzA d b k t r - (r : ℤ))) := by rw [h]

private theorem bpz_b_mul_p (hd : 3 ≤ d) :
    (b : ℤ) * bpzP d b k t r = bpzA d b k t r * bpzQ d b k t r := by
  rw [← bpz_a_mul_pdiv hd, ← bpz_b_mul_pdiv hd]
  ring

private theorem bpz_pos_params (hd : 3 ≤ d) (hb : 1 ≤ b) (hkt : 1 ≤ k + t) :
    1 ≤ bpzD d b k t ∧ 1 ≤ bpzA d b k t r ∧ 1 ≤ bpzP d b k t r ∧
      1 ≤ bpzQ d b k t r ∧ 0 ≤ bpzPdivA d b k t r := by
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
  have hbd1 : (1 : ℤ) ≤ (b : ℤ) ^ (d - 1) := one_le_pow₀ hb1
  have hbd2 : (1 : ℤ) ≤ (b : ℤ) ^ (d - 2) := one_le_pow₀ hb1
  have hD : 1 ≤ bpzD d b k t := by
    unfold bpzD
    have hcases : (1 : ℤ) ≤ (k : ℤ) ∨ (1 : ℤ) ≤ (t : ℤ) := by omega
    rcases hcases with hk | ht
    · have : (1 : ℤ) ≤ (k : ℤ) * (b : ℤ) ^ (d - 1) := one_le_mul_of_one_le_of_one_le hk hbd1
      have : (0 : ℤ) ≤ (t : ℤ) * (b : ℤ) ^ (d - 2) := by positivity
      linarith
    · have : (1 : ℤ) ≤ (t : ℤ) * (b : ℤ) ^ (d - 2) := one_le_mul_of_one_le_of_one_le ht hbd2
      have : (0 : ℤ) ≤ (k : ℤ) * (b : ℤ) ^ (d - 1) := by positivity
      linarith
  have ha : 1 ≤ bpzA d b k t r := by
    have h := bpz_b_mul_D (r := r) (k := k) (t := t) (b := b) hd
    have h1 : (1 : ℤ) ≤ (b : ℤ) * bpzD d b k t := one_le_mul_of_one_le_of_one_le hb1 hD
    linarith [Int.natCast_nonneg r]
  have ha2 : (1 : ℤ) ≤ bpzA d b k t r ^ (d - 2) := one_le_pow₀ ha
  have ha3 : (1 : ℤ) ≤ bpzA d b k t r ^ (d - 3) := one_le_pow₀ ha
  have hlinP : 1 ≤ (k : ℤ) * bpzA d b k t r + (t : ℤ) * bpzD d b k t := by
    have hcases : (1 : ℤ) ≤ (k : ℤ) ∨ (1 : ℤ) ≤ (t : ℤ) := by omega
    rcases hcases with hk | ht
    · have : (1 : ℤ) ≤ (k : ℤ) * bpzA d b k t r := one_le_mul_of_one_le_of_one_le hk ha
      have : (0 : ℤ) ≤ (t : ℤ) * bpzD d b k t := by positivity
      linarith
    · have : (1 : ℤ) ≤ (t : ℤ) * bpzD d b k t := one_le_mul_of_one_le_of_one_le ht hD
      have : (0 : ℤ) ≤ (k : ℤ) * bpzA d b k t r := by positivity
      linarith
  have hP : 1 ≤ bpzP d b k t r := one_le_mul_of_one_le_of_one_le ha2 hlinP
  have hlinQ : 1 ≤ (k : ℤ) * (b : ℤ) * bpzA d b k t r + (t : ℤ) * (bpzA d b k t r - (r : ℤ)) := by
    have har : 1 ≤ bpzA d b k t r - (r : ℤ) := by
      rw [← bpz_b_mul_D hd]
      exact one_le_mul_of_one_le_of_one_le hb1 hD
    have hcases : (1 : ℤ) ≤ (k : ℤ) ∨ (1 : ℤ) ≤ (t : ℤ) := by omega
    rcases hcases with hk | ht
    · have : (1 : ℤ) ≤ (k : ℤ) * (b : ℤ) * bpzA d b k t r :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hb1) ha
      have : (0 : ℤ) ≤ (t : ℤ) * (bpzA d b k t r - (r : ℤ)) := by positivity
      linarith
    · have : (1 : ℤ) ≤ (t : ℤ) * (bpzA d b k t r - (r : ℤ)) :=
        one_le_mul_of_one_le_of_one_le ht har
      have : (0 : ℤ) ≤ (k : ℤ) * (b : ℤ) * bpzA d b k t r := by positivity
      linarith
  have hQ : 1 ≤ bpzQ d b k t r := one_le_mul_of_one_le_of_one_le ha3 hlinQ
  have hPdiv : 0 ≤ bpzPdivA d b k t r := by
    unfold bpzPdivA
    exact mul_nonneg (by positivity) (by linarith)
  exact ⟨hD, ha, hP, hQ, hPdiv⟩

private theorem bpzAMat_map_sub_q (d b k t r : ℕ) :
    (bpzAMat d b k t r).map (Int.cast : ℤ → ℝ) -
        (bpzQ d b k t r : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (bpzXMat d b k t r).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [bpzAMat, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  split_ifs <;> simp

private theorem bpzAMat_e0_norm (hd : 3 ≤ d) (hb : 1 ≤ b) (hkt : 1 ≤ k + t) :
    let q' := bpzQ d b k t r
    let e0 : Fin d → ℤ := fun j => if j.1 = 0 then 1 else 0
    e0 ≠ 0 ∧
      ‖((bpzAMat d b k t r).map (Int.cast : ℤ → ℝ)).mulVec (fun j => (e0 j : ℝ))‖ =
        (q'.toNat : ℝ) := by
  intro q' e0
  obtain ⟨_, _, _, hQ1, hPdiv0⟩ := bpz_pos_params (r := r) hd hb hkt
  have hq_nat : (q'.toNat : ℤ) = q' := Int.toNat_of_nonneg (by linarith)
  have hq_real : (q'.toNat : ℝ) = (q' : ℝ) := by exact_mod_cast hq_nat
  have he0_ne : e0 ≠ 0 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    simp [e0] at h0
  refine ⟨he0_ne, ?_⟩
  let z0 : Fin d := ⟨0, by omega⟩
  let vec : Fin d → ℝ := ((bpzAMat d b k t r).map (Int.cast : ℤ → ℝ)).mulVec (fun j => (e0 j : ℝ))
  have hvec : ∀ i : Fin d, vec i = (bpzAMat d b k t r i z0 : ℝ) := fun i => by
    change (∑ j : Fin d, (bpzAMat d b k t r i j : ℝ) * (e0 j : ℝ)) = _
    rw [Finset.sum_eq_single z0]
    · simp [e0, z0]
    · intro j _ hne
      have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [e0, hj0]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  have hcoord0 : vec z0 = (q' : ℝ) := by
    rw [hvec z0]
    have hX0 : bpzXMat d b k t r z0 z0 = 0 := by
      simp [bpzXMat, z0, show ¬ (0 : ℕ) = d - 2 by omega, show ¬ (0 : ℕ) = d - 1 by omega]
    have hA0 : bpzAMat d b k t r z0 z0 = q' := by
      rw [bpzAMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, hX0, smul_eq_mul,
        mul_one, add_zero]
    rw [hA0]
  have hcoord_le : ∀ i : Fin d, ‖vec i‖ ≤ (q' : ℝ) := by
    intro i
    rw [hvec i, Real.norm_eq_abs]
    by_cases hi0 : i.1 = 0
    · have hi : i = z0 := Fin.ext hi0
      rw [hi, ← hvec z0, hcoord0, abs_of_nonneg (by exact_mod_cast (by linarith : (0 : ℤ) ≤ q'))]
    · by_cases hi1 : i.1 = 1
      · have hne : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
        have hlt : 1 < d - 1 := by omega
        have hX : bpzXMat d b k t r i z0 = -(bpzPdivA d b k t r) := by
          simp only [bpzXMat, Matrix.of_apply]
          rw [ite_eq_left ⟨by omega, by omega, by dsimp [z0]; omega⟩]
        have hA : bpzAMat d b k t r i z0 = -(bpzPdivA d b k t r) := by
          rw [bpzAMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, hX,
            smul_zero, zero_add]
        rw [hA, Int.cast_neg, abs_neg, abs_of_nonneg (by exact_mod_cast hPdiv0)]
        have hleZ : bpzPdivA d b k t r ≤ q' := by
          have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
          calc bpzPdivA d b k t r
              = 1 * bpzPdivA d b k t r := (one_mul _).symm
            _ ≤ (b : ℤ) * bpzPdivA d b k t r := mul_le_mul_of_nonneg_right hb1 hPdiv0
            _ = q' := bpz_b_mul_pdiv hd
        exact_mod_cast hleZ
      · have hne : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
        have hX : bpzXMat d b k t r i z0 = 0 := by
          simp only [bpzXMat, Matrix.of_apply]
          have c1 : ¬ (0 < i.1 ∧ i.1 < d - 1 ∧ z0.1 + 1 = i.1) := by dsimp [z0]; omega
          have c2 : ¬ (i.1 = d - 1 ∧ z0.1 = d - 2) := by dsimp [z0]; omega
          have c3 : ¬ (i.1 = d - 1 ∧ z0.1 = d - 1) := by dsimp [z0]; omega
          have c4 : ¬ (i.1 = 0 ∧ z0.1 = d - 2) := by dsimp [z0]; omega
          have c5 : ¬ (i.1 = 0 ∧ z0.1 = d - 1) := by dsimp [z0]; omega
          rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
        have hA : bpzAMat d b k t r i z0 = 0 := by
          rw [bpzAMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, hX,
            smul_zero, zero_add]
        rw [hA, Int.cast_zero, abs_zero]
        exact_mod_cast (by linarith : (0 : ℤ) ≤ q')
  rw [hq_real]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast (by linarith : (0 : ℤ) ≤ q'))]
    exact hcoord_le
  · calc (q' : ℝ) = ‖vec z0‖ := by
          rw [hcoord0, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast (by linarith : (0 : ℤ) ≤ q'))]
      _ ≤ ‖vec‖ := norm_le_pi_norm vec z0

private theorem bpzP_real_eq (hd : 3 ≤ d) (hb : 1 ≤ b) (hkt : 1 ≤ k + t) :
    ((bpzP d b k t r : ℤ) : ℝ) =
      (((bpzA d b k t r : ℤ) : ℝ) / (b : ℝ)) ^ d *
        (1 - (r : ℝ) / ((bpzA d b k t r : ℤ) : ℝ) -
          (r : ℝ) * (t : ℝ) * (b : ℝ) ^ (d - 1) / ((bpzA d b k t r : ℤ) : ℝ) ^ 2) := by
  obtain ⟨_, ha1, _, _, _⟩ := bpz_pos_params (r := r) hd hb hkt
  have ha_ne : ((bpzA d b k t r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by linarith : bpzA d b k t r ≠ 0)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [div_pow]
  field_simp [ha_ne, hb_ne]
  have hbd : (b : ℝ) ^ d = (b : ℝ) ^ (d - 1) * (b : ℝ) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hbd1 : (b : ℝ) ^ (d - 1) = (b : ℝ) ^ (d - 2) * (b : ℝ) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  have had : ((bpzA d b k t r : ℤ) : ℝ) ^ d =
      ((bpzA d b k t r : ℤ) : ℝ) ^ (d - 2) * ((bpzA d b k t r : ℤ) : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hbD_real : (b : ℝ) * ((bpzD d b k t : ℤ) : ℝ) = ((bpzA d b k t r : ℤ) : ℝ) - (r : ℝ) := by
    exact_mod_cast bpz_b_mul_D (r := r) hd
  have hkbd : (k : ℝ) * (b : ℝ) ^ d =
      ((bpzA d b k t r : ℤ) : ℝ) - (t : ℝ) * (b : ℝ) ^ (d - 1) - (r : ℝ) := by
    have ha_def : ((bpzA d b k t r : ℤ) : ℝ) =
        (k : ℝ) * (b : ℝ) ^ d + (t : ℝ) * (b : ℝ) ^ (d - 1) + (r : ℝ) := by
      unfold bpzA; push_cast; rfl
    linarith
  have hp_def : ((bpzP d b k t r : ℤ) : ℝ) =
      ((bpzA d b k t r : ℤ) : ℝ) ^ (d - 2) *
        ((k : ℝ) * ((bpzA d b k t r : ℤ) : ℝ) + (t : ℝ) * ((bpzD d b k t : ℤ) : ℝ)) := by
    unfold bpzP; push_cast; rfl
  rw [hp_def, had]
  set A : ℝ := ((bpzA d b k t r : ℤ) : ℝ)
  set D : ℝ := ((bpzD d b k t : ℤ) : ℝ)
  calc A ^ (d - 2) * ((k : ℝ) * A + (t : ℝ) * D) * (b : ℝ) ^ d * A ^ 2
      = A ^ (d - 2) * A ^ 2 *
          (((k : ℝ) * (b : ℝ) ^ d) * A + (t : ℝ) * (b : ℝ) ^ (d - 1) * ((b : ℝ) * D)) := by
        rw [hbd]; ring
    _ = A ^ (d - 2) * A ^ 2 *
          ((A - (t : ℝ) * (b : ℝ) ^ (d - 1) - (r : ℝ)) * A +
            (t : ℝ) * (b : ℝ) ^ (d - 1) * (A - (r : ℝ))) := by rw [hkbd, hbD_real]
    _ = A ^ (d - 2) * A ^ 2 * (A * (A - (r : ℝ)) - (r : ℝ) * (t : ℝ) * (b : ℝ) ^ (d - 1)) := by
        ring

end Part3Helpers

end BPZProof

/-! ### Theorem 5.2 (`thm:bpz-pert`) and Corollary 5.3 (`cor:bpz-conj`) -/

/-- Exact determinant, inverse, principal minors, `P_0` property, `L_∞` minimum distance, and
subgroup independence bound for the 5-parameter BPZ perturbation family. -/
theorem thm_bpz_pert : stmt_thm_bpz_pert := by
  intro d b k t r hd hb hkt
  refine ⟨⟨BPZProof.bpzBMat_det hd hb, BPZProof.bpzAMat_mul_bpzBMat hd hb⟩,
    ⟨BPZProof.bpzXMat_principal_minors hd, BPZProof.bpzXMat_isP0 hd⟩, fun h2b => ?_⟩
  obtain ⟨_, ha1, hP1, hQ1, _⟩ := BPZProof.bpz_pos_params (r := r) hd hb hkt
  have hp_eq : ((bpzP d b k t r).toNat : ℤ) = bpzP d b k t r := Int.toNat_of_nonneg (by linarith)
  have hq_eq : ((bpzQ d b k t r).toNat : ℤ) = bpzQ d b k t r := Int.toNat_of_nonneg (by linarith)
  have hp1_nat : 1 ≤ (bpzP d b k t r).toNat := by omega
  have hq1_nat : 1 ≤ (bpzQ d b k t r).toNat := by omega
  have h2qZ : 2 * bpzQ d b k t r ≤ bpzP d b k t r := by
    have hmul : bpzA d b k t r * (2 * bpzQ d b k t r) ≤ bpzA d b k t r * bpzP d b k t r := by
      have hbp := BPZProof.bpz_b_mul_p (k := k) (t := t) (r := r) (b := b) hd
      calc bpzA d b k t r * (2 * bpzQ d b k t r)
          = 2 * (bpzA d b k t r * bpzQ d b k t r) := by ring
        _ = (2 * (b : ℤ)) * bpzP d b k t r := by rw [← hbp]; ring
        _ ≤ bpzA d b k t r * bpzP d b k t r := mul_le_mul_of_nonneg_right h2b (by linarith)
    exact le_of_mul_le_mul_left hmul (by linarith)
  have h2q_nat : 2 * (bpzQ d b k t r).toNat ≤ (bpzP d b k t r).toNat := by omega
  have hP0 : IsP0Matrix ((bpzAMat d b k t r).map (Int.cast : ℤ → ℝ) -
      ((bpzQ d b k t r).toNat : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hq_real : ((bpzQ d b k t r).toNat : ℝ) = ((bpzQ d b k t r : ℤ) : ℝ) := by
      exact_mod_cast hq_eq
    rw [hq_real, BPZProof.bpzAMat_map_sub_q]
    exact BPZProof.bpzXMat_isP0 hd
  have hAB : bpzAMat d b k t r * bpzBMat d b k t r =
      ((bpzP d b k t r).toNat : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    rw [hp_eq]; exact BPZProof.bpzAMat_mul_bpzBMat hd hb
  have hBdet : (bpzBMat d b k t r).det = ((bpzP d b k t r).toNat : ℤ) := by
    rw [hp_eq]; exact BPZProof.bpzBMat_det hd hb
  obtain ⟨hminGe, hsubgrp⟩ :=
    lem_p0_crit d (bpzAMat d b k t r) (bpzBMat d b k t r) (bpzP d b k t r).toNat
      (bpzQ d b k t r).toNat (by omega) hp1_nat hq1_nat h2q_nat hAB hBdet hP0
  obtain ⟨he0_ne, he0_norm⟩ := BPZProof.bpzAMat_e0_norm (k := k) (t := t) (r := r) hd hb hkt
  exact ⟨⟨hminGe, _, he0_ne, he0_norm⟩, hsubgrp, BPZProof.bpzP_real_eq hd hb hkt⟩

/-- Resolution of both Buys–Polak–Zuiddam `P_0`-matrix perturbation conjectures for all `d ≥ 3`
and `l ≥ 1`. -/
theorem cor_bpz_conj : stmt_cor_bpz_conj := by
  intro d l hd hl
  obtain ⟨⟨hdet, hmul⟩, ⟨_, hP0X⟩, hpart3⟩ := thm_bpz_pert d 2 l 1 1 hd (by omega) (by omega)
  have h2b : 2 * (2 : ℤ) ≤ bpzA d 2 l 1 1 := by
    unfold bpzA
    have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ d := by
      have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      linarith
    have h1 : (8 : ℤ) ≤ (l : ℤ) * (2 : ℤ) ^ d := by
      calc (8 : ℤ) = 1 * 8 := (one_mul 8).symm
        _ ≤ (l : ℤ) * (2 : ℤ) ^ d := mul_le_mul (by omega) hpow (by norm_num) (by positivity)
    have h2 : (0 : ℤ) ≤ (1 : ℤ) * (2 : ℤ) ^ (d - 1) := by positivity
    push_cast
    linarith
  obtain ⟨hminEq, hsubgrp, _⟩ := hpart3 h2b
  refine ⟨hmul, hdet, hminEq, ?_, hsubgrp⟩
  rw [BPZProof.bpzAMat_map_sub_q]
  exact hP0X

end GoodBox
